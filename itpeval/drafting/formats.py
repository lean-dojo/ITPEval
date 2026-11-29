"""Native statement formats, prompt instructions, and checker budgets."""

PROVER_DISPLAY = {
    "lean4":     "Lean 4",
    "rocq":      "Rocq (Coq)",
    "isabelle":  "Isabelle/HOL",
    "hol-light": "HOL Light",
    "acl2":      "ACL2",
    "agda":      "Agda",
    "hol4":      "HOL4",
    "metamath":  "Metamath",
    "mizar":     "Mizar",
    "pvs":       "PVS",
}

STATEMENT_FENCE_ALIASES = {
    "lean4": {"lean", "lean4"},
    "rocq": {"coq", "rocq"},
    "isabelle": {"isabelle", "isabelle/hol"},
    "hol-light": {"hol-light", "hol_light", "hollight", "ocaml"},
    "acl2": {"acl2", "lisp"},
    "agda": {"agda"},
    "hol4": {"hol4", "sml", "standard-ml"},
    "metamath": {"metamath", "mm"},
    "mizar": {"mizar"},
    "pvs": {"pvs"},
}

PROVER_TIMEOUTS = {
    "lean4": 60,
    "rocq": 60,
    "isabelle": 120,
    "hol-light": 300,
    "acl2": 120,
    "agda": 120,
    "hol4": 300,
    "metamath": 60,
    "mizar": 300,
    "pvs": 300,
}

STATEMENT_TARGET_INSTRUCTIONS = {
    "lean4": (
        "Return a complete Lean file whose theorem proofs are left as `sorry`."
    ),
    "rocq": (
        "Return a complete Rocq file whose theorem proofs are left `Admitted`."
    ),
    "isabelle": (
        "Return a complete Isabelle theory whose theorem proofs are `sorry`."
    ),
    "hol-light": (
        "Bind each proposition as a quoted HOL term; do not call `prove`."
    ),
    "acl2": (
        "Encode the proposition as a predicate-valued `defun`, then emit "
        "`(value-triple :itpeval-statement-checked)` and `:q`; do not use "
        "proof or axiom-admission events."
    ),
    "agda": (
        "Encode the proposition as a type/Set definition; do not use "
        "`postulate` or provide an inhabitant."
    ),
    "hol4": (
        "Bind each proposition as a quoted HOL term. Do not call `prove`, "
        "`new_theory`, or `export_theory`; the verifier owns the theory wrapper."
    ),
    "metamath": (
        "Encode each unproved assertion with `$a`; do not use `$p`."
    ),
    "mizar": (
        "Return a complete article and wrap each unproved theorem between "
        "`::$P-` and `::$P+` with the required empty `proof end;` block."
    ),
    "pvs": (
        "Encode each proposition as a Boolean definition, not a LEMMA, "
        "THEOREM, AXIOM, or POSTULATE."
    ),
}
