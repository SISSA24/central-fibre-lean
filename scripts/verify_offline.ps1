param(
    [string]$LabRoot = 'C:\GOLDBACH_AI_LAB',
    [string]$BuildDir = ''
)

$ErrorActionPreference = 'Stop'
$RepoRoot = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
if ([string]::IsNullOrWhiteSpace($BuildDir)) {
    $BuildDir = Join-Path $RepoRoot 'build'
}

$lean = Join-Path $LabRoot 'runtime\lean-4.28.0-windows\bin\lean.exe'
$mathlib = Join-Path $LabRoot 'runtime\mathlib-v4.28.0'

if (-not (Test-Path -LiteralPath $lean)) {
    throw "lean.exe not found at $lean"
}
if (-not (Test-Path -LiteralPath $mathlib)) {
    throw "Mathlib v4.28.0 not found at $mathlib"
}

Write-Host "=== 1. Checking Lean version ==="
& $lean --version
if ($LASTEXITCODE -ne 0) { throw "lean --version failed with exit code $LASTEXITCODE" }

Write-Host "=== 2. Scanning Lean sources for forbidden tokens (comments stripped) ==="
$forbidden = '\b(sorry|admit|native_decide|ofReduceBool|sorryAx)\b|(?m)^\s*(axiom|unsafe)\b'
$leanFiles = @(Get-Item -LiteralPath (Join-Path $RepoRoot 'CentralFibre.lean')) +
    @(Get-ChildItem -LiteralPath (Join-Path $RepoRoot 'CentralFibre') -Filter '*.lean' | Sort-Object Name)

foreach ($f in $leanFiles) {
    $raw = [System.IO.File]::ReadAllText($f.FullName)
    # Strip Lean block comments (/- ... -/) and line comments (-- ...)
    $noBlock = [regex]::Replace($raw, '/-[\s\S]*?-/', '')
    $codeOnly = [regex]::Replace($noBlock, '(?m)--.*$', '')
    if ($codeOnly -cmatch $forbidden) {
        $match = [regex]::Match($codeOnly, $forbidden)
        throw "Forbidden token '$($match.Value)' detected in code of $($f.FullName)"
    }
}
Write-Host "OK: $($leanFiles.Count) Lean files clean (zero sorry/admit/native_decide/ofReduceBool/axiom/unsafe in code)."

Write-Host "=== 3. Preparing build directory ==="
$cfBuild = Join-Path $BuildDir 'CentralFibre'
New-Item -ItemType Directory -Force -Path $cfBuild | Out-Null

$pkgPaths = @(Get-ChildItem -LiteralPath (Join-Path $mathlib '.lake\packages') -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake\build\lib\lean'
})
$mathlibLeanPath = Join-Path $mathlib '.lake\build\lib\lean'
$oldLeanPath = $env:LEAN_PATH
$env:LEAN_PATH = (@($BuildDir, $mathlibLeanPath) + $pkgPaths) -join ';'

$modules = @(
    'CF3History',
    'CF3',
    'CF4Counterexample',
    'Torsion',
    'TheoremT',
    'HoleFree',
    'UniformBoundR4',
    'ExcessZero'
)

$totalSw = [System.Diagnostics.Stopwatch]::StartNew()
try {
    Push-Location -LiteralPath $RepoRoot
    foreach ($mod in $modules) {
        $src = Join-Path 'CentralFibre' "$mod.lean"
        $out = Join-Path $cfBuild "$mod.olean"
        $stdout = Join-Path $BuildDir "$mod.stdout.log"
        $stderr = Join-Path $BuildDir "$mod.stderr.log"
        Write-Host "Compiling $src ..."
        $sw = [System.Diagnostics.Stopwatch]::StartNew()
        $p = Start-Process -FilePath $lean -ArgumentList @('-o', $out, $src) -WorkingDirectory $RepoRoot -PassThru -WindowStyle Hidden -RedirectStandardOutput $stdout -RedirectStandardError $stderr
        $null = $p.Handle
        if (-not $p.WaitForExit(840000)) {
            $p.Kill()
            $p.WaitForExit()
            throw "Timeout (14 min) compiling $src"
        }
        $sw.Stop()
        if ($p.ExitCode -ne 0) {
            $errText = [System.IO.File]::ReadAllText($stderr)
            $outText = [System.IO.File]::ReadAllText($stdout)
            throw "Lean failed ($($p.ExitCode)) on $src`nSTDOUT:`n$outText`nSTDERR:`n$errText"
        }
        Write-Host ("  OK ({0:N1} s)" -f $sw.Elapsed.TotalSeconds)
    }

    Write-Host "=== 4. Running root module axiom audit (CentralFibre.lean) ==="
    $rootOut = Join-Path $RepoRoot 'VERIFICATION_LOG.txt'
    $rootErr = Join-Path $BuildDir 'CentralFibre.stderr.log'
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $p = Start-Process -FilePath $lean -ArgumentList @('CentralFibre.lean') -WorkingDirectory $RepoRoot -PassThru -WindowStyle Hidden -RedirectStandardOutput $rootOut -RedirectStandardError $rootErr
    $null = $p.Handle
    if (-not $p.WaitForExit(300000)) {
        $p.Kill()
        $p.WaitForExit()
        throw "Timeout (5 min) checking CentralFibre.lean"
    }
    $sw.Stop()
    if ($p.ExitCode -ne 0) {
        $errText = [System.IO.File]::ReadAllText($rootErr)
        $outText = [System.IO.File]::ReadAllText($rootOut)
        throw "Lean failed ($($p.ExitCode)) on CentralFibre.lean`nSTDOUT:`n$outText`nSTDERR:`n$errText"
    }
    Write-Host ("  OK ({0:N1} s)" -f $sw.Elapsed.TotalSeconds)

    $logText = [System.IO.File]::ReadAllText($rootOut)
    if ($logText -match '\b(sorryAx|ofReduceBool|declaration uses)\b') {
        throw "Forbidden dependency detected in VERIFICATION_LOG.txt"
    }

    $expectedTheorems = @(
        'CF028.cf3',
        'CentralFibre.example_weights',
        'CentralFibre.central_autocorrelation_bound',
        'CF030.T',
        'CF030.T_exactSupport',
        'CFNHoleFree.recomb_signed_eq',
        'CFNHoleFree.hereditary_hole_free_domination',
        'CFNHoleFree.A_H6_fails_CF4',
        'CFNHoleFree.H6_no_4cycle',
        'CFNUniformR4.signed_double_le_zero',
        'CFNUniformR4.chatgpt_core_bound',
        'CFNUniformR4.W6_family_ratio_6',
        'ExcessZero.central_maximal'
    )
    $allowed = @('propext', 'Classical.choice', 'Quot.sound')

    Write-Host "=== 5. Axiom audit summary ==="
    foreach ($thm in $expectedTheorems) {
        $esc = [regex]::Escape($thm)
        $mDep = [regex]::Match($logText, "'$esc' depends on axioms: \[([^\]]*)\]")
        $mNone = [regex]::Match($logText, "'$esc' does not depend on any axioms")
        if ($mDep.Success) {
            $axioms = @($mDep.Groups[1].Value -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' })
            foreach ($ax in $axioms) {
                if ($ax -notin $allowed) {
                    throw "Unexpected axiom '$ax' for theorem $thm"
                }
            }
            Write-Host "  PASS: $thm -> [$($axioms -join ', ')]"
        } elseif ($mNone.Success) {
            Write-Host "  PASS: $thm -> [] (no axioms)"
        } else {
            throw "Missing #print axioms output for $thm in VERIFICATION_LOG.txt"
        }
    }

    $totalSw.Stop()
    Write-Host ("=== ALL $($expectedTheorems.Count) THEOREMS VERIFIED ({0:N1} s total) ===" -f $totalSw.Elapsed.TotalSeconds)
} finally {
    Pop-Location
    $env:LEAN_PATH = $oldLeanPath
}
