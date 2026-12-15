import Rule30.QuickStopFreeRound

/-! Either the six cells reset in eleven ticks, or the row
enters the permanent latched state on the same fixed clock. -/
namespace Rule30.Quick.Stop.Free

def Latched (x : Row) := State (fun i => (field 0 i).1) true x

private theorem west {x : Row} {t : Nat} {s : Box}
    (v : Ready (rail t) s (move x)) (q : t%11=0) (m : low (move x)%2=1) :
    ∀ i : Nat,x (-↑i)=(field 0 i).1 := by
  intro i
  cases i with
  | zero =>
    have a : (low (move x)).testBit 0=x 0 := low_bit _ (i:=0) (by decide)
    rw [Nat.testBit_zero,m] at a
    exact a.symm
  | succ i =>
    have e := v.1 i
    rw [move,rail,field,q,show -(i:Int)-1= -↑(i+1:Nat) by omega] at e
    exact e

theorem Armed.reset {x : Row} (a : Armed x) (e : hit x=false) :
    Armed (run x 11) := by
  have v := round a (t:=11) (by rw [e];decide)
  rw [e] at v
  obtain ⟨j,m⟩ := v.2
  have y : j.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [y] at m
  change low (move (run x 11))%128=29 at m
  have w := west v (by decide) (by omega)
  have u := low_split (run x 11)
  rw [show run x 11 0=(field 0 0).1 from w 0,show (field 0 0).1=true by decide] at u
  exact ⟨w,by simp at u;omega⟩

theorem Armed.latch {x : Row} (a : Armed x) (e : hit x=true) :
    Latched (run x 33) := by
  have v := round a (t:=33) (by rw [e];decide)
  rw [e] at v
  obtain ⟨j,m⟩ := v.2
  have u := low_split (run x 33)
  have y : ∀ i : Fin (layer true 33).size,i.val<(state true).size ∧
      (layer true 33).get i.val=1+2*(state true).get i.val := by decide +kernel
  rw [(y j).2] at m
  change low (move (run x 33))%256=1+2*_ at m
  have w := west v (by decide) (by omega)
  rw [show run x 33 0=(field 0 0).1 from w 0,show (field 0 0).1=true by decide] at u
  refine ⟨w,⟨j.val,(y j).1⟩,?_⟩
  change low (run x 33)%128=(state true).get j.val
  simp at u;omega

theorem Latched.loop {x : Row} (a : Latched x) :
    Latched (run x 11) ∧ Shows true false x := by
  let p : Stream := fun _ => false
  have g : ground p 0=(fun i => (field 0 i).1) := by
    funext i;rw [ground,terminal (n:=0) (fun _ _ => rfl) _ _ (by decide)]
  have y : feed false (fun i => (field 0 i).1)=(fun i => (field 0 i).1) := by
    have h := cycle p 0
    have m : ground p (11*(0+1))=(fun i => (field 0 i).1) := by
      funext i;rw [ground,terminal (n:=0) (fun _ _ => rfl) _ _ (by decide)];rfl
    rw [m,Nat.mul_zero,g] at h
    exact h
  have e : State (feed false (fun i => (field 0 i).1)) true x := y.symm ▸ a
  exact execute e

theorem Latched.aligned {x : Row} (a : Latched x) (j : Nat) :
    Latched (run x (11*j)) := by
  induction j with
  | zero => exact a
  | succ j ih => rw [Nat.mul_succ,run_add];exact ih.loop.1

theorem Latched.read {x : Row} (a : Latched x) (t : Nat) :
    run x t 2=(0x7af:Nat).testBit (t%11) ∧
    (t%11≠1 ∧ t%11≠3 ∧ t%11≠8 ∧ t%11≠10 →
      run x t 3=(0x20:Nat).testBit (t%11)) := by
  have m := ((a.aligned (t/11)).loop.2 (t%11) (by omega)).2
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at m
  exact ⟨m 1 (by decide) (Or.inr (Or.inl (by decide))),
    fun v => m 2 (by decide) (Or.inr (Or.inr v))⟩

end Rule30.Quick.Stop.Free
