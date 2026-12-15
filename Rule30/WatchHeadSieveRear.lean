import Rule30.WatchHeadSieveRewind

/-! A right-bounded row is determined by any later row. The same
statement holds above any moving ray. The edge and a single data bit
therefore recover the entire command state without a step counter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Watched.Control.Motion.Vault (Ray.walk)
variable {x y : Row} {t k : Nat} {s r : Int} {b : Bool}

theorem unique (h : ∀ i>r, x i=y i) (g : run x t=run y t) : x=y := by
  apply Classical.byContradiction
  intro a
  obtain ⟨j,p⟩ := exists_rightmost a h
  exact (p.after t).1 (congrFun g _)

theorem remaining {u : Nat} (h : k=u+t) (b : Bool) :
    run (past k b) (16*u)=past t b := by
  apply unique (r:=63-16*↑t) (t:=16*t)
  · intro i hi
    rw [(rewound k b).2 _ (by omega) _ (by omega)]
    exact ((rewound t b).2 0 (by omega) i (by omega)).symm
  rw [←run_add,←Nat.mul_add,←h,(rewound k b).1,(rewound t b).1]

theorem backTop {w : Nat} (h : ∀ i>r, x i=false)
    (z : Fast.Top (run x t) s (Ray.walk w t)) : Fast.Top x (s-↑t) w := by
  let y : Row := fun j => w.testBit (j-(s-↑t)).toNat
  have a : Fast.Top y (s-↑t) w := by
    intro i
    dsimp [y]
    rw [show (s-↑t+↑i-(s-↑t)).toNat=i by omega]
  have bound (i : Int) (p : i>max r (s-↑t+↑w)) : x i=y i := by
    rw [h _ (by omega)]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  intro i
  rw [←a]
  apply Classical.byContradiction; intro d
  obtain ⟨j,f⟩ := exists_rightmost (fun e => d (congrFun e _)) bound
  have u : s-↑t+↑i≤j := by
    apply Classical.byContradiction; intro v
    exact d (f.2 _ (by omega))
  obtain ⟨k,rfl⟩ : ∃ k : Nat,j=s-↑t+↑k := ⟨(j-(s-↑t)).toNat,by omega⟩
  apply (Ruler.front f t).1
  rw [a.run t k,←z,Ruler.frame]
  congr 1
  omega

def codeBit (b : Bool) : Nat := if b then 0x543 else 0x542

private theorem stable (k : Nat) (b : Bool) :
    Ray.walk (codeBit b) (16*k)=codeBit b := by
  have add (n m y : Nat) : Ray.walk y (n+m)=Ray.walk (Ray.walk y n) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [←Nat.add_assoc,Ray.walk,ih];rfl
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,add,ih];cases b <;> decide +kernel

theorem register (k : Nat) (b : Bool) :
    Fast.Top (past k b) (53-16*↑k) (codeBit b) := by
  rw [show (53:Int)-16*↑k=53-↑(16*k:Nat) by omega]
  apply backTop (x:=past k b) (r:=63-16*↑k) (fun i h => (rewound k b).2 0 (by omega) _ (by omega))
  rw [(rewound k b).1,stable]
  have e := (top [b]).higher 7
  rw [show roof [b]>>>7=codeBit b by cases b <;> decide +kernel] at e
  exact e

theorem edge (k : Nat) (b : Bool) :
    Rightmost (past k b) blank (63-16*↑k) ∧ past k b (53-16*↑k)=b := by
  refine ⟨⟨?_,fun i h => (rewound k b).2 0 (by omega) _ (by omega)⟩,?_⟩
  · rw [show (63:Int)-16*↑k=53-16*↑k+↑(10:Nat) by omega,register]
    unfold blank; cases b <;> decide
  have h := register k b 0
  rw [Int.natCast_zero,Int.add_zero] at h
  rw [h]
  cases b <;> decide

def decode (x : Row) (r : Int) := state ((63-r).toNat/16) (x (r-10))

theorem decoded (h : Rightmost (past k b) blank r) :
    decode (past k b) r=state k b := by
  rw [h.unique (edge k b).1,decode,
    show ((63:Int)-(63-16*↑k)).toNat/16=k by omega,
    show (63:Int)-16*↑k-10=53-16*↑k by omega,(edge k b).2]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
