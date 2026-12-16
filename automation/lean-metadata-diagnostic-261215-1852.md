# Blueprint Lean metadata

The source is `blueprint/blueprint.tex`. Formalization status and instructions
are in `automation/Status.md` and `automation/Instructions.md`. The tracking
directory was renamed from `meta/` to `automation/` in commit `d78afcc`.

An exact-label comparison matched all 45 status entries to the blueprint,
including 10 definitions and 35 results. Each label occurs once. All entries
have a valid status, list public Lean declarations, and reference existing
Lean files. The three labeled conventions introduce notation and standing
assumptions outside the definition and theorem inventory.

Inspection of the preamble, imports and label-adjacent text found no
definitions or uses of `\lean` or `\leanok`. Adding those commands at the
labels would leave undefined LaTeX commands. The metadata workflow therefore
stopped before editing any label. The label and status checks completed.
Rendering of Lean metadata remains blocked on the missing macro definitions.
