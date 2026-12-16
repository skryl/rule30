import Rule30.QueueVetoXnorDiagnostic

/-! The diagnostic's entire future stationary trace. A single
intervention at the sampled site reverses permanent silence versus
permanent storage, with exactly the same alarm times. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open Beacon.Long (test)

variable {x : Row} {v : Bool} {t : Nat}

theorem prefixQuiet (r : Returned x v) (dense : Bool) (l : t<1034844) :
    ¬test Beacon.Long.count dense x t := by
  have g := Bridge.update Vane.table (y:=Sequence.lay Octet.pad Vane.control) r
  have u := Beacon.Long.complete Vane.table (y:=Sequence.lay Octet.pad Vane.control) r
  change Beacon.Long.Frame Beacon.Long.count (run x 830) 541678 (Octet.branch v) at u
  have b := Vane.blank (retained r)
  have e := Beat.silent Octet.tiny g (by rw [←run_add,←run_add,Octet.cost];exact b) dense
  by_cases a : t<830
  · exact fun k => Beacon.Long.gap k a (by unfold Beacon.Long.count;omega) u.blank
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [Beacon.Long.shift]
  by_cases h : i<541678
  · rw [u.exact e.1 _ h]
    exact fun k => (show Octet.branch v≠5 by cases v <;> decide) k.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Beacon.Long.shift]
  exact e.2 _ (by rw [Octet.cost];omega)

theorem following (r : Returned x v) (dense : Bool) (n : Nat) (l : t<1048576) :
    test Beacon.Long.count dense x (1034844+1048576*n+t) ↔
      (n%2=1 ∧ v=true) ∧ t=16671 := by
  have p := loop r n
  have h := Vane.blank (returns p)
  rw [Beacon.Long.shift,Vane.detector p h _ l,Vane.phase,decide_eq_false_iff_not]
  cases v <;> simp [Vane.remembered] <;> omega

theorem trace (r : Returned x v) (dense : Bool) (t : Nat) :
    test Beacon.Long.count dense x t ↔ v=true ∧ ∃k,13732+t=2097152*(k+1)+16671 := by
  by_cases l : t<1034844
  · exact iff_of_false (prefixQuiet r dense l) (by rintro ⟨_,_,e⟩;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have a := following r dense (j/1048576) (show j%1048576<1048576 by omega)
  rw [Nat.add_assoc,Nat.div_add_mod] at a
  rw [a]
  constructor
  · rintro ⟨⟨l,v⟩,u⟩
    exact ⟨v,j/2097152,by omega⟩
  rintro ⟨v,k,e⟩
  exact ⟨⟨by omega,v⟩,by omega⟩

theorem reversed (m : Nat) (a b dense : Bool) (t : Nat) :
    test Beacon.Long.count dense (edit (run (board m a b).x 13732)) t ↔
      a≠b ∧ ∃k,13732+t=2097152*(k+1)+16671 := by
  have z := trace (veto (ready m a b) (admitted m a b)) dense t
  rw [decide_eq_true_iff] at z
  exact z

theorem unbounded (m : Nat) : m<total m := by
  have h := Vane.large (m*3+2)
  unfold total span eight four
  omega

theorem arbitrarilyLate (k : Nat) (a : Bool) :
    ∃ m,(∃j,Triple (Latch.initial P (input m a a)) j) ∧
      ∀ j,Triple (Latch.initial P (input m a a)) j → k<j := by
  refine ⟨k+2,(source _ _ _).explicit.mpr rfl,?_⟩
  intro j h
  have e := late h
  have l := unbounded (k+2)
  omega

end Rule30.QueueVeto.Xnor
