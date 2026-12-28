import Init

theorem sharedImplication : (
  ∀ p q r s t : Prop, p → (p → q) → (q → r) → (q → s) → (r → s → t) → t
) :=
  fun (p q r s t : Prop) (a : p) (a_1 : p → q) (a_2 : q → r) (a_3 : q → s) (a_4 : r → s → t) =>
    let step1 := a_1 a;
    a_4 (a_2 step1) (a_3 step1)
