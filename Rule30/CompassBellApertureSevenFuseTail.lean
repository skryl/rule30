import Rule30.CompassBellApertureSevenFuseWire

/-!
Every predecessor of the clock regains the same western
period after 286 cells, uniformly in its two initial bits.
-/
namespace Rule30.Watched.Control.Seven.Edge.Fuse

def Fixed (s : Row) (d : Nat) := ∀ i : Nat,5≤i → s (-↑(d+i:Nat))=Harbor.rail 11 i

variable {s : Row} {d : Nat}

private theorem reset (h : Fixed (step s) d) (k : Nat) :
    let r : Int := -↑(d+5:Nat)
    let y j := Harbor.rail 11 (5+j)
    pairs y (s r,s (r+1)) k=(s (r-↑k),s (r-↑k+1)) := by
  let r : Int := -↑(d+5:Nat)
  dsimp only
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    rw [pairs,ih,←h _ (by omega),push,step]
    simp only [show -↑(d+(5+k):Nat)=r-↑k by unfold r;omega,
      show -(↑(d+5:Nat):Int)-↑(k+1:Nat)=r-↑k-1 by unfold r;omega,
      show -(↑(d+5:Nat):Int)-↑k=r-↑k by unfold r;omega,Int.sub_add_cancel]
    simp [localRule]

theorem Fixed.prior (h : Fixed (step s) d) : Fixed s (d+286) := by
  let y j := Harbor.rail 11 (5+j)
  have m (p : Pair) (k : Nat) (l : 15≤k) : pairs y p k=Harbor.field 10 (5+k) := by
    induction l with
    | refl =>
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> decide +kernel
    | @step k _ ih =>
      rw [pairs,ih,Nat.add_succ,Harbor.backward 10 (5+k)]
  intro i u
  have p := reset h (i+281)
  dsimp only at p
  rw [m _ (i+281) (by omega),show 5+(i+281)=i+143+143 by omega] at p
  have a := congrArg Prod.fst p.symm
  change s _=Harbor.rail 10 (i+143+143) at a
  rw [show -(↑(d+5:Nat):Int)-↑(i+281:Nat)= -↑(d+286+i:Nat) by omega,
    ←Harbor.period 10] at a
  rw [a,Harbor.rail,Harbor.skew 18 _ (by omega),Harbor.skew 11 _ u]
  rfl

theorem Fixed.iterate {t : Nat} (h : Fixed (run s t) d) : Fixed s (d+286*t) := by
  induction t generalizing d with
  | zero => exact h
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    rw [show d+286*t+286=d+286+286*t by omega]
    exact ih h.prior

theorem start (n : Nat) (b : Bool) : Fixed (preload n b) (286*due n) := by
  rw [←Nat.zero_add (286*due n)]
  apply Fixed.iterate
  rw [(fit n b).1,target,startTime]
  obtain ⟨x,h⟩ := Spark.waiting (n+1)
  intro i u
  rw [Nat.zero_add,h,Spark.whole,Spring.replace]
  split
  · rw [flip,if_neg (by omega),Control.left,Spark.diff _ (by omega)]
  rw [Control.left,Spark.diff _ (by omega)]

end Rule30.Watched.Control.Seven.Edge.Fuse
