import Rule30.DoubleRelayPortColumnLaunch
import Rule30.DoubleTapePentColumnAgreement

/-! The empty and live controls have identical columns except for a
single extra high in every pass returning the empty tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open PeriodTest
open Beat (trace)

theorem periodic (t : Nat) : trace live (t+19698)=trace live t := by
  let i := t/6566
  let j := t%6566
  have r : 6566*i+j=t := Nat.div_add_mod _ _
  have b : j<6566 := by unfold j;omega
  have g : 6566*(i+3)+j=t+19698 := by omega
  rw [←g]
  conv => rhs;rw [←r]
  by_cases l : j=1253
  · have e (m : Nat) : trace live (6566*m+1253)=false := by
      rw [live,PeriodTest.read (cost 1),sample]
      change decide (state 1 1 (m+1)=0)=false
      rw [cycle,decide_eq_false (nonzero _)]
    rw [l,e,e]
  exact PeriodTest.compare (cost 1) (fixed 1) 1 1 (Nat.zero_le _) b l

theorem pairSample (i : Nat) :
    trace live (6566*i+1253)=false ∧ trace finite (6566*i+1253)=decide (1≤i) := by
  rw [live,finite,PeriodTest.read (cost 1),PeriodTest.read (cost 1),sample,sample]
  change decide (state 1 1 (i+1)=0)=false ∧ decide (state 1 2 (i+1)=0)=_
  rw [cycle,decide_eq_false (nonzero _),decide_eq_decide.mpr (stopped i)]
  exact ⟨rfl,rfl⟩

theorem difference (t : Nat) :
    trace finite t≠trace live t ↔ ∃ n,t=7819+6566*n := by
  let i := t/6566
  let j := t%6566
  have r : 6566*i+j=t := Nat.div_add_mod _ _
  have b : j<6566 := by unfold j;omega
  conv => lhs;rw [←r]
  by_cases e : j=1253
  · rw [e,(pairSample i).1,(pairSample i).2]
    simp only [ne_eq,decide_eq_false_iff_not]
    exact ⟨fun _ => ⟨i-1,by omega⟩,by rintro ⟨n,d⟩;omega⟩
  have a := PeriodTest.compare (cost 1) (fixed 1) 1 2 (Nat.zero_le i) b e
  change trace live _=trace finite _ at a
  rw [show 6566*(i+3)+j=6566*i+j+19698 by omega,periodic] at a
  exact iff_of_false (fun h => h a.symm) (by rintro ⟨n,d⟩;omega)

theorem phase (n : Nat) :
    Stream.tape (board 1) (6*n)=Stream.tape (board 1) 0 := by
  have r : ∀ j, 0≤j → board 1 (j+6*n)=board 1 j := by
    intro j _
    have e : control 1 (j+6*n)=control 1 j := by
      apply Fin.ext;unfold control Relay.phase;dsimp;omega
    rw [board,board,e]
  simpa using Stream.repeated r

theorem aligned {x : Row} {s : State} {n : Nat} (a : Slot 1 (6*n) x s) (t : Nat) :
    trace (run x 5903) t=trace (Stream.input (board 1) s) t := by
  have k : Stream.Ready (board 1) 0 (run x 5903) s := by
    obtain ⟨d,m⟩ := a.convert
    rw [phase] at d
    exact ⟨d,m⟩
  exact PeriodTest.same (cost 1) k (Stream.start _ _) t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
