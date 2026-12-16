import Rule30.TrackPairReadControlDates

/-! The usual arithmetic delay also specifies a candidate patch location.
The clock receives only a strobe number and a fixed table. -/
namespace Rule30.TrackPairRead.Control
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open Serial (scale)
set_option Elab.async false
set_option maxHeartbeats 2100000

def key (p : CTS.Program) (n x : Nat) : Option Nat :=
  match Wide.plan p n x with
  | none => none
  | some d => if d<height n then some (height n-(d+1)) else none

def proposal (p : CTS.Program) (e : Nat) : Option Nat :=
  let n := length p e
  if scale (panel p)≤e then key p n (e/rowSize p n%2^n) else none

theorem keyOf (p : CTS.Program) (w h : Word) :
    key p h.length (Wide.bits h)=some (body w) ↔
    trial p ((Queue.code p).row w) h := by
  rw [verified]
  change _ ↔ h=w++written p h
  let v := written p h
  have b : body h<height h.length := Queue.bounded h
  by_cases l : v.length≤h.length
  · rw [key,Wide.planCorrect,if_pos l]
    change (if delay h v<height h.length then some (height h.length-(delay h v+1))
      else none)=some (body w) ↔ h=w++v
    constructor
    · intro g
      apply align (h.length-v.length) 0 w v h (by omega)
      split at g
      · simp only [Option.some.injEq] at g
        unfold delay at *
        omega
      contradiction
    intro g
    have m : h.length-v.length=w.length := by simp [g]
    have q : body h=body w+height w.length*body v := g ▸ Queue.append w v
    rw [delay,m,if_pos (by omega)]
    exact congrArg some (by omega)
  rw [key,Wide.planCorrect,if_neg l]
  have g : h≠w++written p h := by
    intro e
    have t := congrArg List.length e
    rw [List.length_append] at t
    unfold v at l
    omega
  simp [g]

theorem labelled (p : CTS.Program) (e : Nat) (a : scale (panel p)≤e) :
    proposal p e=key p (label p e).length (Wide.bits (label p e)) := by
  simp only [proposal,if_pos a,label,(Wide.unpacked ..).1,(Wide.unpacked ..).2]

theorem agrees (p : CTS.Program) (w : Word) (e : Nat) :
    proposal p e=some (body w) ↔
    scale (panel p)≤e ∧ trial p ((Queue.code p).row w) (label p e) := by
  by_cases a : scale (panel p)≤e
  · rw [labelled p e a,keyOf]
    simp [a]
  simp [proposal,a]

theorem bounded {p : CTS.Program} {e a : Nat} (l : proposal p e=some a) :
    dist p a≤e := by
  have d : scale (panel p)≤e := by
    by_cases g : scale (panel p)≤e
    · exact g
    simp [proposal,g] at l
  have h : a<height (length p e) := by
    rw [proposal] at l
    simp only [if_pos d,key] at l
    split at l
    · contradiction
    split at l
    · simp only [Option.some.injEq] at l;omega
    contradiction
  have z : span p≤scale (panel p) := by unfold span scale;omega
  apply Nat.le_trans _ (buffer p e d)
  have k := Nat.le_of_lt h
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul z k) k)
  rw [Nat.mul_assoc,height,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem space (p : CTS.Program) (e : Nat) (a : scale (panel p)≤e) :
    Wide.budget p (length p e)≤e :=
  Nat.le_trans (Wide.quota ..) (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) (buffer p e a))

end Rule30.TrackPairRead.Control
