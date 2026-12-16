import Rule30.TrackQuorumSurvey
import Rule30.TrackQuorumWindows

/-! Unconditional finite-window false alarms on the universal
eight-phase interpreter. The same 11,385 readings already include
every word in both directions, before any input affects this site. -/
namespace Rule30.TrackQuorum
open Plan.Packed (pack pack_bit pack_lt)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem horizontalTen (w : Word) (f : Nat → Bool) :
    ∃t : Nat,t≤11384 ∧ ∀i : Nat,i<10 → run (Track.Fixed.encoding.row w) t i=f i := by
  obtain ⟨t,l,r⟩ := (Scan.coverage (pack f 10) (pack_lt f 10)).1
  refine ⟨t,by omega,fun i h => ?_⟩
  rw [Header.fixed w _ _ (by unfold Header.span;omega) (by unfold Header.span;omega),
    ←r i h,pack_bit,decide_eq_true h,Bool.true_and]

theorem verticalTen (w : Word) (f : Nat → Bool) :
    ∃t : Nat,t+9≤11384 ∧ ∀i : Nat,i<10 → run (Track.Fixed.encoding.row w) (t+i) 0=f i := by
  let g := fun i : Nat => f (9-i)
  obtain ⟨j,l,d,r⟩ := (Scan.coverage (pack g 10) (pack_lt g 10)).2
  refine ⟨j-10,by omega,fun i h => ?_⟩
  have y : 9-i<10 := by omega
  rw [Header.fixed w _ _ (by unfold Header.span;omega) (by unfold Header.span;omega),
    show j-10+i+1=j-(9-i) by omega,Int.zero_add,←r (9-i) y (by omega),
    pack_bit,decide_eq_true y,Bool.true_and]
  unfold g
  rw [show 9-(9-i)=i by omega]

def extend (v : Fin 10 → Bool) (i : Nat) := if h : i<10 then v ⟨i,h⟩ else false

theorem horizontalFalse (P : (Fin 10 → Bool) → Prop) (a : ∃v,P v) (n : Nat) :
    ¬Track.Fixed.report (infinite n) ∧ ∃t : Nat,t≤11384 ∧
      P (fun i => run (infinite n) t i.val) := by
  obtain ⟨v,e⟩ := a
  obtain ⟨t,l,u⟩ := horizontalTen (Track.Fixed.input loop ⟨0,n,0⟩) (extend v)
  refine ⟨never n,t,l,?_⟩
  have q : (fun i : Fin 10 => run (infinite n) t i.val)=v := by
    funext i
    exact (u i.val i.isLt).trans (dif_pos i.isLt)
  rw [q]
  exact e

theorem verticalFalse (P : (Fin 10 → Bool) → Prop) (a : ∃v,P v) (n : Nat) :
    ¬Track.Fixed.report (infinite n) ∧ ∃t : Nat,t+9≤11384 ∧
      P (fun i => run (infinite n) (t+i.val) 0) := by
  obtain ⟨v,e⟩ := a
  obtain ⟨t,l,u⟩ := verticalTen (Track.Fixed.input loop ⟨0,n,0⟩) (extend v)
  refine ⟨never n,t,l,?_⟩
  have q : (fun i : Fin 10 => run (infinite n) (t+i.val) 0)=v := by
    funext i
    exact (u i.val i.isLt).trans (dif_pos i.isLt)
  rw [q]
  exact e

end Rule30.TrackQuorum
