import Init

theorem nestedCongruence : ∀ (α : Type) (f : α → α) (x y : α), x = y → f (f x) = f (f y) :=
  fun (α : Type) (f : α → α) (x y : α) (a : x = y) => congrArg (fun (x : α) => f (f x)) a
