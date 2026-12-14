import Rule30.CompassBorrowPages

/-!
A single stationary marker reports joint zero. Exclusion on the
positive and negative parts of the trajectory covers every physical
tick, including those during the conditional write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler
open Four.Signed (alarm East)
open Four (sweep)
open Switch (Strip)

private theorem armed : Quick.Ready literal := by decide +kernel

private theorem clean (n : Nat) :
    (Quick.Decade.round literal n).testBit 0=true ∧
    (Quick.Decade.round literal n).testBit 1=true := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Quick.Decade.claim (Quick.Decade.stable armed n)
    exact ⟨h.2.1,h.2.2.1⟩

theorem report (t : Nat) : alarm.fires (run seed t) ↔ t=0 := by
  by_cases a : t=0
  · subst t
    refine iff_of_true ?_ rfl
    rw [run,Four.Signed.alarm.iff]
    intro i hi
    rw [seed.low]
    exact (show ∀ k : Fin 9, literal.testBit k.val=(167:Nat).testBit k.val by decide) ⟨i,hi⟩
  obtain ⟨n,u,lo,hi,rfl⟩ : ∃ n u : Nat, 0<u ∧ u≤10 ∧ t=10*n+u :=
    ⟨(t-1)/10,(t-1)%10+1,by omega,by omega,by omega⟩
  apply iff_of_false _ a
  intro h
  apply Four.Signed.Marker.absent (clean n).1 (clean n).2 lo hi
  intro i hi'
  have e := (Four.Signed.alarm.iff _).mp h i hi'
  rw [show run seed (10*n+u) i=run (Quick.Decade.row literal) (10*n+u) (↑i+1)
    from Switch.translate _ _ _ _,Quick.Decade.phase armed n u hi,show (i:Int)+1=1+i by omega,
    Quick.Decade.east] at e
  exact e

private def prior := 0x258e300c04eec9

private theorem previous : Strip (page (-1)) 0 prior := by
  let row : Row := fun j => prior.testBit j.toNat
  have e : East row := by
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show prior<2^54 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have s : Strip row 0 prior := by intro i;simp [row]
  have g := s.after 64
  rw [show sweep 1 prior 64=literal by decide +kernel] at g
  have q : ∀ j≥0, page (-1) j=row j := by
    apply Switch.reverse (page.east _) e 64
    rw [page.next,show (-1:Int)+1=0 by omega,page.zero]
    intro j hj
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=↑i := ⟨j.toNat,by omega⟩
    rw [seed.low]
    simpa using (g i).symm
  intro i
  rw [q _ (by omega),s]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private theorem prior_check : ∀ d : Fin 53, ¬∀ i : Fin 9,
    (sweep 1 prior (63-d.val)).testBit (i.val+d.val+1)=(167:Nat).testBit i.val :=
  by decide +kernel

private theorem close {k : Nat} (lo : 11≤k) (hi : k<64) :
    ¬ alarm.fires (run (world (-1)) k) := by
  intro h
  let d : Fin 53 := ⟨63-k,by omega⟩
  apply prior_check d
  intro i
  have e := (Four.Signed.alarm.iff _).mp h i i.isLt
  rw [world.at,show (↑i.val:Int)-64*(-1)-k=0+↑(i.val+d.val+1:Nat) by simp only [d];omega,
    previous.after k] at e
  rw [show 63-d.val=k by simp only [d];omega]
  exact e

theorem before (z : Int) (t : Nat) (h : 64*z+t<0) :
    ¬alarm.fires (run (world z) t) := by
  by_cases far : 64*z+t≤ -54
  · intro p
    have e := (Four.Signed.alarm.iff _).mp p 0 (by decide)
    rw [world.at,(page.east z).after t _ (by omega)] at e
    contradiction
  let n := (-1-z).toNat
  have a : z+n= -1 := by unfold n;omega
  rw [show t=64*n+(t-64*n) by omega,run_add,world.after,a]
  exact close (by omega) (by omega)

theorem exact_signal (z : Int) (t : Nat) :
    alarm.fires (run (world z) t) ↔ 64*z+t=0 := by
  by_cases future : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [world.natural,← run_add,report]
    omega
  by_cases prior : 64*z+t<0
  · exact ⟨fun h => False.elim (before z t prior h),by omega⟩
  let n := (-z).toNat
  have a : z+n=0 := by unfold n;omega
  rw [show t=64*n+(t-64*n) by omega,run_add,world.after,a,world.zero,report]
  omega

end Rule30.Rotor.Front.Pair.Compass.Borrow
