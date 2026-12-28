import Init

theorem keepLeft : ∀ p q : Prop, p → q → p :=
  fun (p q : Prop) (a : p) (_unused : q) => a
