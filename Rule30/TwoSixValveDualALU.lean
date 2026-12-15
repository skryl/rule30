import Rule30.TwoSixValveDual

/-!
The dual-predicate digit is computed directly. The second literal
input is assembled from raw wires and the first physical sample.
All samples lie on one unmodified trajectory of the standard head.
-/
namespace Rule30.Two.Six.Valve.Dual
open Ray.Field (Board Calibrated)
open ALU (Wire measured)

structure Reply where
  lag : Nat
  value : Nat

def split (s : Board) (d e : Nat) : Reply :=
  let t := (xorWire d).time s
  let lo := (xorWire d).sample s
  let z := replaceLow lo e
  let u := s.after t
  ⟨t+(topWire z).time u,Log.triple lo ((midWire z).sample u) ((topWire z).sample u)⟩

def merge (s : Board) (d e : Nat) : Reply :=
  let t := (topWire e).time s
  let mi := (midWire e).sample s
  let hi := (topWire e).sample s
  let z := pair d mi
  let u := s.after t
  ⟨t+(xorWire z).time u,Log.triple ((xorWire z).sample u) mi hi⟩

def sample (s : Board) (mode : Mode) (a b c : Nat) : Reply :=
  match mode with
  | .stay => ⟨(ALU.copy b).lo.time s,(ALU.copy b).result s⟩
  | .twice => split s a b
  | .third => split s b c
  | .triple => merge s b a
  | .half => merge s c b

variable {s : Board} {a b c d e : Nat}

theorem order (s : Board) (d : Nat) : (midWire d).time s<(topWire d).time s := by
  simp [Wire.time,midWire,topWire]

theorem split_eq (h : Calibrated s) (r : Head s) (u : d<6) (v : e<6) :
    (split s d e).value=parts d e ∧ (split s d e).lag≤863 := by
  let t := (xorWire d).time s
  let z := replaceLow (xorWire d).value e
  have x : (xorWire d).sample s=(xorWire d).value := measured h r _ u
  have l : z<6 := (valid v _).1
  have y : (midWire z).sample (s.after t)=(midWire z).value :=
    measured (h.after _) (r.after h _) _ l
  have w : (topWire z).sample (s.after t)=(topWire z).value :=
    measured (h.after _) (r.after h _) _ l
  have p := (reached r u false).1
  have q := (reached (r.after h t) l false).1
  rw [split]
  dsimp only
  rw [x]
  constructor
  · rw [show replaceLow (xorWire d).value e=z from rfl,
      show (xorWire d).time s=t from rfl,y,w]
    rfl
  change t+(seek (s.after t) z false+248)≤863
  have : t=seek s d false+105 := rfl
  omega

theorem merge_eq (h : Calibrated s) (r : Head s) (u : d<6) (v : e<6) :
    (merge s d e).value=blend d e ∧ (merge s d e).lag≤863 := by
  let t := (topWire e).time s
  let z := pair d (midWire e).value
  have l : z<6 := (valid u _).2
  have y : (midWire e).sample s=(midWire e).value := measured h r _ v
  have w : (topWire e).sample s=(topWire e).value := measured h r _ v
  have x : (xorWire z).sample (s.after t)=(xorWire z).value :=
    measured (h.after _) (r.after h _) _ l
  have p := (reached r v false).1
  have q := (reached (r.after h t) l false).1
  rw [merge]
  dsimp only
  rw [y,w]
  constructor
  · rw [show pair d (midWire e).value=z from rfl,show (topWire e).time s=t from rfl,x]
    rfl
  change t+(seek (s.after t) z false+105)≤863
  have : t=seek s e false+248 := rfl
  omega

theorem performed (h : Calibrated s) (r : Head s) (mode : Mode)
    (u : a<6) (v : b<6) (w : c<6) :
    (sample s mode a b c).value=formula mode a b c ∧
    (sample s mode a b c).lag≤863 := by
  cases mode with
  | stay =>
    have e := (reached r v false).1
    have p := ALU.computed h r .stay u v w
    change (ALU.copy b).result s=b at p
    have z := ALU.arithmetic .stay u v w
    exact ⟨p.trans z.symm,show seek s b false+316≤863 by omega⟩
  | twice => exact split_eq h r u v
  | third => exact split_eq h r v w
  | triple => exact merge_eq h r v u
  | half => exact merge_eq h r w v

theorem computed (h : Calibrated s) (r : Head s) (mode : Mode)
    (u : a<6) (v : b<6) (w : c<6) :
    let q := sample s mode (symbol a) (symbol b) (symbol c)
    q.value=symbol (gate mode a b c) ∧ q.lag≤863 := by
  obtain ⟨e,l⟩ := performed h r mode (legal u) (legal v) (legal w)
  exact ⟨e.trans (arithmetic mode u v w),l⟩

end Rule30.Two.Six.Valve.Dual
