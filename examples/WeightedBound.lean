import Init

theorem weightedBound : ∀ x y : Int, 3*x + 2*y ≤ 5 → -x + y ≤ 0 → y ≤ 1 :=
  fun (x y : Int) (a : 3 * x + 2 * y ≤ 5) (a_1 : -x + y ≤ 0) =>
    Int.le_of_not_gt fun (h : 1 < y) =>
      Int.lt_irrefl (5 + 3 * 0 + 5 * y)
        (Int.lt_of_lt_of_le
          (Eq.mpr
            (congrArg (fun (x : Int) => 5 + 3 * 0 + 5 * y < x)
              (Eq.trans
                (Eq.symm
                  (Lean.Grind.CommRing.Expr.denote_toPolyX_k
                    (Lean.RArray.branch 1 (Lean.RArray.leaf x) (Lean.RArray.leaf y)) false
                    (((((Lean.Grind.CommRing.Expr.num (Int.ofNat 3)).mul
                                  (Lean.Grind.CommRing.Expr.var 0)).add
                              ((Lean.Grind.CommRing.Expr.num (Int.ofNat 2)).mul
                                (Lean.Grind.CommRing.Expr.var 1))).add
                          ((Lean.Grind.CommRing.Expr.num (Int.ofNat 3)).mul
                            ((Lean.Grind.CommRing.Expr.var 0).neg.add
                              (Lean.Grind.CommRing.Expr.var 1)))).add
                      ((Lean.Grind.CommRing.Expr.num (Int.ofNat 5)).mul
                        ((Lean.Grind.CommRing.Expr.num (Int.ofNat 1)).add
                          (Lean.Grind.CommRing.Expr.num (Int.ofNat 1)))))))
                (Lean.Grind.CommRing.Expr.denote_toPolyX_k
                  (Lean.RArray.branch 1 (Lean.RArray.leaf x) (Lean.RArray.leaf y)) false
                  ((((Lean.Grind.CommRing.Expr.num (Int.ofNat 5)).add
                            ((Lean.Grind.CommRing.Expr.num (Int.ofNat 3)).mul
                              (Lean.Grind.CommRing.Expr.num (Int.ofNat 0)))).add
                        ((Lean.Grind.CommRing.Expr.num (Int.ofNat 5)).mul
                          (Lean.Grind.CommRing.Expr.var 1))).add
                    (Lean.Grind.CommRing.Expr.num (Int.ofNat 5))))))
            (Int.lt_add_of_pos_right (5 + 3 * 0 + 5 * y) (of_decide_eq_true (id (Eq.refl true)))))
          (Int.add_le_add
            (Int.add_le_add a (Int.mul_le_mul_of_nonneg_left a_1 (Int.zero_le_ofNat 3)))
            (Int.mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp h) (Int.zero_le_ofNat 5))))
