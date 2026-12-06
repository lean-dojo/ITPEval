---
name: check-acl2
description: Check an ACL2 port by certifying the book, confirming the named event and reviewing trust tags, axioms and skipped proofs.
---

# Check an ACL2 proof

Certify the book and its included books in the project's ACL2 environment, normally with the community books' `cert.pl`. Inspect the certification flags, including those in the book's .acl2 file. Default certification restricts skipped proofs, added axioms and trust tags. Record any explicit relaxation and its justification.

Inspect the admitted `defthm` event and its formula in the resulting world. In ACL2, admission of a theorem by the prover is expected. `skip-proofs` bypasses that work. Check the hypotheses actually present in the logical formula, especially when the source uses types or guards. [ACL2 book certification policy](https://acl2.org/doc/index-seo.php?xkey=BUILD____CUSTOM-CERTIFY-BOOK-COMMANDS) · [ACL2 skip-proofs](https://acl2.org/doc/index-seo.php?xkey=ACL2____SKIP-PROOFS)

Configure the port's per-file checker to require successful certification or a positive native result. The locked ACL2 profile checks that the named theorem event was admitted.
