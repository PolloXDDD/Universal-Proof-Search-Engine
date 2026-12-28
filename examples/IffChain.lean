import Init

theorem iffChain : ∀ p q r : Prop, (p ↔ q) → (q ↔ r) → (p ↔ r) :=
  fun (p q r : Prop) (a : p ↔ q) (a_1 : q ↔ r) =>
    { mp := fun (h : p) => a_1.mp (a.mp h), mpr := fun (h : r) => a.mpr (a_1.mpr h) }
