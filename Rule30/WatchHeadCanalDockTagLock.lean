import Rule30.WatchHeadCanalDockTag

/-! The terminal lock never presents another tap identifier,
regardless of the upper suffix. Four transient words represent
all possible paths back to a prefix of an identifier. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
open Packet Plan.Packed

private def okay (z : Nat) : Bool := z != 666 && z != 1713 && z != 1120 && z != 1472

private def next (t z : Nat) (a : Bool) :=
  evolve (Plan.Packed.join 1 1 (clock t).toNat (Plan.Packed.join 1 11 z a.toNat)) 1%2^11

private theorem table : ∀ p : Fin 13, ∀ z∈safe p.val, okay z=true →
    ∀ a : Bool, let y := next p.val z a
    y∈safe ((p.val+1)%13) ∧ okay y=true ∧ y≠747 := by decide +kernel

private def sealed (x : Row) (t : Nat) :=
  Lower x 0 t ∧ ∃ z∈safe (t%13), okay z=true ∧ Has x 1 11 z

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

private theorem vanishes {x : Row} {z : Nat} (p : Has x 1 11 z)
    (l : z<2^11) (h : z≠747) : read x=0 := by
  apply Classical.byContradiction
  intro e
  apply h
  rw [←positive e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,number,pack_bit]
  by_cases a : i<11
  · rw [decide_eq_true a,decide_eq_true (by omega : i<23),p _ a]
    rfl
  rw [decide_eq_false a,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem step {x : Row} {t : Nat} (h : sealed x t) :
    sealed (Rule30.step x) (t+1) ∧ read (Rule30.step x)=0 := by
  obtain ⟨l,z,hz,k,u⟩ := h
  have a : Locked x 0 t := ⟨l,z,hz,u⟩
  obtain ⟨f,g,b⟩ := table ⟨t%13,by omega⟩ _ hz k (x (1+↑(11:Nat)))
  have r : clock (t%13)=clock t := by simp [clock]
  simp only [next,r,show (t%13+1)%13=(t+1)%13 by omega] at f g b
  have m := literal x 0
  rw [l.current] at m
  have v := (m.append (u.append (literal x _))).after (m:=11) 1 (by decide)
  have p : Has (Rule30.step x) 1 11 (next t z (x (1+↑(11:Nat)))) := by
    intro i hi
    rw [next,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact v _ hi
  exact ⟨⟨a.step.2.1,_,f,g,p⟩,vanishes p (Nat.mod_lt _ (by decide)) b⟩

theorem clear (s : Deck) (t : Nat) : read (run s.source (t+1))=0 := by
  have h : sealed (run s.source t) (4+t) := by
    induction t with
    | zero =>
      refine ⟨s.lock.1,747,by decide,by decide,?_⟩
      intro i l
      rw [run,show (1:Int)+↑i=0+↑(1+i:Nat) by omega,s.top]
      have h := congrArg (fun k => Nat.testBit k (1+i)) s.safe
      dsimp only at h
      rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : 1+i<12),Bool.true_and] at h
      rw [h,show 747=1495>>>1 by decide,Nat.testBit_shiftRight]
    | succ t ih => exact (step ih).1
  exact (step h).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
