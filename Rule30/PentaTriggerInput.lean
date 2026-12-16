import Rule30.PentaTriggerRead

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

open Rotor.Front.Pair.Compass.Queue (data)
open TrackOrigin (literal)

def pin : Int := 2
def leading : Word := [true,false]
def suffix (c : CTS.Program) (u v : Tape) (k : Nat) : Word :=
  [false,false,false,false] ++ Binary.encode (back u v k) ++ (if k=0 then [false] else []) ++ data c ++ [true]

theorem layout (c : CTS.Program) (u v : Tape) (q : Bool) (k : Nat) :
    (literal c).data (input q u v k)=leading ++ q::suffix c u v k := by
  rw [(TrackOrigin.compact ..).2.2]
  simp [input,leading,suffix,List.append_assoc]

theorem oneBit (s t : Word) (n : Nat) :
    (s++false::t)[n]?≠(s++true::t)[n]? ↔ n=s.length := by
  induction s generalizing n with
  | nil => cases n <;> simp
  | cons x s ih => cases n <;> simp [ih]

theorem single (c : CTS.Program) (u v : Tape) (k : Nat) (i : Int) :
    Observer.row c (input false u v k) i≠Observer.row c (input true u v k) i ↔ i=pin := by
  have f : pin=↑(leading).length := by rfl
  rw [f,Observer.row,Observer.row,Encoding.row,Encoding.row,layout,layout]
  dsimp only [literal,Int.sub_zero]
  by_cases l : i<0
  · rw [if_pos l,if_pos l];simp;omega
  rw [if_neg l,if_neg l]
  simp only [Int.sub_zero]
  have x := oneBit (leading) (suffix c u v k) i.toNat
  by_cases e : i.toNat<(leading).length+((suffix c u v k).length+1)
  · have a : i.toNat<(leading++false::suffix c u v k).length := by simpa using e
    have b : i.toNat<(leading++true::suffix c u v k).length := by simpa using e
    rw [dif_pos a,dif_pos b]
    rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at x
    simp only [Option.some.injEq,ne_eq] at x
    simp only [List.get_eq_getElem,ne_eq]
    apply x.trans
    omega
  simp [e];omega

end Rule30.Penta.Trigger
