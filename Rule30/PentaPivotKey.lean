import Rule30.PentaSpliceColumns

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}
def key (c : Bool) := 36726 + (if c then 393216 else 131072)

def codes (c : Bool) := [key c,140453,140453]
def bundle (c : Bool) (y : Row) := Dense.load (codes c) y

theorem safe (c : Bool) :
    Dense.safe (key c)=true := by decide +revert +kernel

theorem guarded (c : Bool) :
    (codes c).all Dense.safe=true := by
  rw [codes,List.all_cons,safe]
  decide +kernel

def segment : Op := ⟨13,18,key false,10⟩

theorem guard : segment.Safe := by
  constructor
  · exact Nat.le_of_lt (by change 10<13;decide)
  · change 18≤20;decide
  · change ∀i : Fin 4,∀j : Fin 256,segment.guard i.val j.val=true
    decide +kernel

def rest (y : Row) := Dense.load [140453,140453] y
def short (y : Row) := segment.load (rest y)
def behind (x : Row) : Row := fun i => x (i-1)

theorem arm (h : LeftEq (behind x) (short y)) (k : x (-1)=c) :
    LeftEq x (bundle c y) := by
  obtain ⟨a,t⟩ := readied guard h
  have exactKey : (Dense.cmd (key c)).Present x := by
    have f : Has (behind x) (-18) 18 (key false) := a
    intro i l
    change i<19 at l
    change (key c).testBit i=x (-19+i)
    by_cases u : i<18
    · have h' := f.replace (m:=18) (b:=key c) (by decide)
        (by cases c <;> decide)
      rw [h' i u,behind,show (-18:Int)+i-1= -19+i by omega]
    rw [show i=18 by omega,show (-19:Int)+↑(18:Nat)= -1 by decide,k]
    cases c <;> decide
  have s := Dense.shielded (safe c)
  have r := ready s (rest y)
  intro i l
  apply recover s (n:=(-i).toNat) exactKey r.1 _ i (by omega) l
  intro j _ v
  have z := t j v
  change run (fun i => x (i-1)) 13 (j+13-18)=_ at z
  rw [Recurrent.translate,show j+13-18-1=j+13-19 by omega] at z
  exact z.trans (r.2 j v).symm

end Rule30.Penta.Pivot
