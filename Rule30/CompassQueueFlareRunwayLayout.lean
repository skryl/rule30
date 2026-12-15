import Rule30.CompassQueueFlareRunwayAccount

/-! One direct encoding for all binary words of length at most
two, including a distinct empty row. No region depends on an
alarm date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Quick.Seven.Library.Steer (base wall Present)
open Fast (Top)
open Pulse (Word)

inductive Tape where
  | empty
  | single (a : Bool)
  | pair (a b : Bool)
deriving DecidableEq

def tape : Tape → Word
  | .empty => []
  | .single a => [a]
  | .pair a b => [a,b]

def take : Word → Tape
  | [] => .empty
  | [a] => .single a
  | a::b::_ => .pair a b

theorem readBack (s : Tape) : take (tape s)=s := by cases s <;> rfl

theorem short {w : Word} (h : w.length≤2) : tape (take w)=w := by
  match w with
  | [] | [_] | [_,_] => rfl
  | _::_::_::_ => simp at h

def bits : Tape → Nat
  | .empty => fuel false true ^^^ 2^9 ^^^ 2^10
  | .single a => fuel a true ^^^ 2^9
  | .pair a b => fuel a b

def place (z : Nat) : Row := fun i =>
  if i<0 then base i else if i<42 then (0xaa9c7f2a:Nat).testBit i.toNat
  else z.testBit (i-42).toNat

def start (s : Tape) := place (bits s)

def code : Encoding where
  left := Anchor.code.left
  right := Anchor.code.right
  start _ := 0
  data w := List.ofFn fun i : Fin 79 => start (take w) ↑i.val

theorem size (s : Tape) : bits s<2^37 := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

theorem encoded (w : Word) : code.row w=start (take w) := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn]
  split
  · rename_i h
    simp only [start,place,h,if_true,Anchor.code,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn,base]
    congr 2
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (↑(i-0).toNat:Int)=i by omega]
  rw [start,place,if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (size _) (Nat.pow_le_pow_right (by decide) (by omega)))]
  change (⟨[false],by decide⟩ : Period).read _=false
  simp [Period.read]

theorem prepared (z : Nat) : Present (place z) 0 true := by
  constructor
  · intro i hi
    rw [place,if_pos hi,wall,Int.sub_zero]
  intro i hi
  change i<32 at hi
  rw [place,if_neg (by omega),if_pos (by omega),Int.zero_add,show (↑i:Int).toNat=i by omega]
  rfl

theorem supply (z : Nat) : Top (place z) 42 z := by
  intro i
  rw [place,if_neg (by omega),if_neg (by omega),show (42+↑i-(42:Int)).toNat=i by omega]

theorem upper (s : Tape) : Top (start s) 42 (bits s) := supply _

theorem bottom (z : Nat) : Top (place z) (-10) (beginning z) := by
  intro i
  rw [beginning,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : i<52
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false]
    have g : ∀ i : Fin 52,place 0 (-10+↑i.val)=(0x2aa71fca8c2:Nat).testBit i.val :=
      by decide +kernel
    rw [←g ⟨i,h⟩]
    simp only [place,if_pos (show -10+(↑i:Int)<42 by omega)]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2aa71fca8c2<2^52)
    (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,decide_eq_true (by omega),
    Bool.true_and,place,if_neg (by omega),if_neg (by omega),show (-10+↑i-(42:Int)).toNat=i-52 by omega]

theorem switch (z e : Nat) :
    Copy.flip (place z) (42+↑e)=place (z ^^^ 2^e) := by
  funext i
  rw [Copy.flip,place,place,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i<42
  · rw [if_neg (show i≠42+↑e by omega),if_pos l,if_pos l]
  by_cases h : i=42+↑e
  · rw [if_pos h,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg h,decide_eq_false (by omega),Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
