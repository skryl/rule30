import Rule30.TrackPairReadNineMinimal

/-! A concrete nine-state transition table. The lower and upper
bounds agree for the prescribed output on all binary streams. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Reader (State)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2200000

def code : State → Fin 9
  | .cold i => ⟨i.val,by omega⟩
  | .live i => ⟨i.val+3,by omega⟩
  | .pending false => 7
  | .pending true => 8

def table : Shift.Machine Bool 9 where
  init := 0
  step s b :=
    let low : Fin 9 → Fin 9 := List.get [1,2,2,4,5,6,6,8,5]
    let high : Fin 9 → Fin 9 := List.get [0,0,3,0,0,3,7,0,0]
    (if b then high s else low s,decide (s=8) && !b)

theorem agreement (s : State) (b : Bool) :
    table.step (code s) b=(code (Reader.transition s b).1,(Reader.transition s b).2) := by
  cases s <;> decide +revert +kernel

theorem packed (f : Nat → Bool) (t : Nat) :
    Shift.state table f t=code (Reader.state f t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Shift.state,Reader.state,ih,agreement]

theorem same (f : Nat → Bool) (t : Nat) : Shift.hit table f t=Reader.hit f t := by
  rw [Shift.hit,Reader.hit,packed,agreement]

theorem sharp : ∃d : Shift.Machine Bool 9,(∀f t,Shift.hit d f t=Reader.hit f t) ∧
    ∀m,∀u : Shift.Machine Bool m,(∀f t,Shift.hit u f t=Shift.hit d f t) → 9≤m := by
  refine ⟨table,same,?_⟩
  intro m u g
  exact minimal u (fun f t => (g f t).trans (same f t))

theorem fixedPacked (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ Shift.hit table (sample Fixed.source x) t=true) ↔ Two.CM.Terminates p s := by
  simp only [same]
  exact fixed p s cut

theorem twinPacked (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ Shift.hit table (sample Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s := by
  simp only [same]
  exact twin p s cut

end Rule30.TrackPairRead.Nine
