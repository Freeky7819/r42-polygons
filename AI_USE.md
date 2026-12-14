# Use of AI systems

Generative AI was used substantially. The research direction, the questions and the decision to
pursue this problem came from the human author, Damjan Žakelj. The roles were:

- **Claude (Anthropic):** connected the author's ideas to the mathematics; derived the invariant
  metric and the norm threshold κ*(n) for identical polygons; wrote the blind test prompts,
  preregistrations and literature search; wrote the formal Lean statements before any proof existed;
  reviewed the Lean proof and rebuilt it independently; wrote this English write-up and the numerical
  checks.
- **Neon (a non-OpenAI model, used in fresh context windows that saw only the problem text):**
  independently proved, in three separate blind rounds, the identical-polygon theorem, the norm bound,
  and the different-polygon theorem with the fibre lemma and the triangle counterexample. It also
  gave a blind back-translation of the Lean statements, which matched the intended meaning.
- **Codex (OpenAI):** wrote the Lean 4 proofs against the fixed, previously committed statements.
- A second back-translation by another model raised objections; these were checked and found not to
  apply (the pure products are vertices of the maximal product and have no neighbourhood in it).

Each step was preregistered: criteria were committed before the step ran, and statements were not
changed after results. The Lean proof was rebuilt independently from the same source (same SHA-256)
and checked with `#print axioms` and `leanchecker`.
