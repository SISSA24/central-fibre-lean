# Checklist de publication (sans affiliation universitaire)

**Auteur :** Aissa EL Moussaoui

Tout le paquet local est prêt dans `C:\GOLDBACH_AI_LAB\publication\central-fibre-lean`.
Suivez ces 6 étapes simples dans l'ordre :

---

## Étape 1 — Créer le dépôt GitHub et pousser le code

1. Créez un nouveau dépôt **public** sur GitHub nommé `central-fibre-lean` (sans cocher « Add a README » ni « Add a license »).
2. Depuis PowerShell dans `C:\GOLDBACH_AI_LAB\publication\central-fibre-lean`, lancez :
   ```powershell
   git remote add origin https://github.com/<VOTRE_PSEUDO>/central-fibre-lean.git
   git push -u origin main
   ```

## Étape 2 — Vérifier le badge CI vert sur GitHub Actions

1. Allez dans l'onglet **Actions** de votre dépôt GitHub.
2. Attendez la fin du workflow **Lean 4 Build & Axiom Check** (quelques minutes, grâce au cache Mathlib).
3. Vérifiez qu'il passe au **vert** : cela prouve publiquement que Lean 4.28.0 recompile tout de zéro sans `sorry` et avec les seuls axiomes standards.

## Étape 3 — Compiler le PDF du preprint sur Overleaf (gratuit)

1. Créez un projet vide sur [Overleaf](https://www.overleaf.com).
2. Importez les deux fichiers du dossier `paper/` :
   - `paper/central_fibre.tex`
   - `paper/references.bib`
3. Cliquez sur **Recompile**, relisez le PDF (~7 à 10 pages) et téléchargez-le (`central_fibre.pdf`).

## Étape 4 — Obtenir un DOI permanent sur Zenodo (gratuit, sans parrainage)

1. Créez un compte sur [Zenodo](https://zenodo.org) (vous pouvez vous connecter avec GitHub).
2. Activez l'intégration GitHub → Zenodo pour votre dépôt `central-fibre-lean`.
3. Sur GitHub, créez une **Release** `v1.0.0` (titre : `v1.0.0 — Lean 4.28.0 formalization and preprint`) et joignez-y le fichier `central_fibre.pdf` en pièce jointe.
4. Zenodo archive automatiquement le dépôt + crée un **DOI permanent** (ex. `10.5281/zenodo.XXXXXXX`), qui horodate officiellement votre travail.
5. (Optionnel) Remplacez `<GITHUB_URL>` et `<ZENODO_DOI_URL>` dans vos messages de présentation.

## Étape 5 — Obtenir une relecture experte et vérifier l'antériorité

1. **Leanprover Zulip (`leanprover.zulipchat.com`) :** postez le texte prêt à l'emploi de `outreach/ZULIP_POST.md` dans `#announce` (ou `#maths`).
2. **MathOverflow (`mathoverflow.net`) :** postez la question prête à l'emploi de `outreach/MATHOVERFLOW_QUESTION.md` pour vérifier auprès des spécialistes si la séparation $d=3$ / $d=4$ est déjà connue sous un autre nom.
3. **Suite possible (arXiv / revue) :** une fois les premiers retours reçus, demandez un *endorsement* (parrainage) à un chercheur intéressé pour déposer sur arXiv (`math.CO` ou `cs.LO`), ou soumettez à *Electronic Journal of Combinatorics* (gratuit), *Discrete Mathematics*, *CPP/ITP* ou *Journal of Automated Reasoning*.

## Étape 6 — (Optionnel) Candidater au Researcher Access Program d'OpenAI

Une fois vos liens **GitHub (CI verte)** et **Zenodo (DOI)** en ligne, vous pouvez déposer une demande trimestrielle de crédits API (jusqu'à 1 000 \$) sur :
https://openai.com/form/researcher-access-program-application/

**Angle recommandé :** évaluation et fiabilisation des raisonnements mathématiques des LLM par vérification formelle Lean 4 (avec ce dépôt public comme preuve de faisabilité), en demandant des crédits API pour étendre la formalisation et les tests sur les problèmes ouverts (Conjecture E / borne optimale $R_4$).
