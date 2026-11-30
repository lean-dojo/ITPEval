---
name: check-mizar
description: Check a Mizar port in its accommodated article and verify the MML environment, theorem references and proof obligations.
---

# Check a Mizar proof

Keep the article's environment directives and its Mizar/MML release together. Run `mizf` or the project's equivalent accommodation and full verification sequence. Check the verifier's diagnostics and the article's error file when the driver produces one. Parser-only and analyzer-only passes stop before proof checking.

Compare the target statement with its source, including types, mode qualifications and any `given` assumptions. Inspect registrations and imported theorems that make the proof go through implicitly. Inspect proof suppression directives such as `@proof` and `::$P-` before accepting a result. [Mizar article workflow](https://mizar.uwb.edu.pl/system/index.html) · [Mizar Verifier](https://mizar.uwb.edu.pl/system/verifier.html)

Configure the port checker for the article's environment. The locked Mizar profile checks the reviewed statement in the accommodated article. ITPEval does not report a transitive axiom list for an arbitrary Mizar theorem.
