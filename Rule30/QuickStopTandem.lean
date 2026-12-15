import Rule30.QuickStopTripletContact
import Rule30.QuickStopFreeFreshEdit

/-! Two writes on one fixed-head run. The ordinary source is the
two-rule cyclic tag table (ε, 01). Separate controls omit either
write by changing a single enable contact while preserving the tape. -/
namespace Rule30.Quick.Stop.Free.Port.Tandem

abbrev Pins := Nat → Bool
abbrev Word := List Bool

def wires (x : Row) : Pins := fun k => x (1+↑(k-1:Nat))
def bits (z : Nat) : Pins := fun k => z.testBit (k-1)
def size (p : Pins) : Nat :=
  if !p 40 && (p 28 == p 30) then 3
  else if p 33 || (!p 27 && !p 32) then
    if p 31 then 1 else if p 21 then 0 else 4
  else if p 21 || p 34 then 2 else 5

def front (p : Pins) := p 29 ^^ p 35 ^^ !p 45
def enable (p : Pins) := p 23 ^^ p 26 ^^ !p 29
def slots (p : Pins) : Word :=
  [front p,p 37 ^^ (p 34 || p 44),p 21 || (p 30 == p 33),p 24,p 43]
def read (p : Pins) := (slots p).take (size p)
def tape (x : Row) := read (wires x)
def head (x : Row) := front (wires x)
def gate (x : Row) := enable (wires x)
def append (x : Row) := head x && gate x

def seed : Nat := 0x2c829a837aa5a8e
def initial := seedRow seed
def input : Word := [false,true,false,true,false]
def code := [false,true]
def writes (a b : Bool) (j : Nat) := (j==1 && a) || (j==3 && b)
def queue (a b : Bool) : Nat → Word
  | 0 => input
  | j+1 => (queue a b j).tail ++ if writes a b j then code else []
def count (a b : Bool) := 5+2*a.toNat+2*b.toNat
def due (a b : Bool) := 22*count a b+32

theorem wires_seed (z : Nat) : wires (seedRow z)=bits z :=
  funext (fun k => east z (k+1) (k-1) (by omega))

theorem gates (x : Row) (i : Int) (h : i=26 ∨ i=23) :
    tape (Triplet.flip x i)=tape x ∧ head (Triplet.flip x i)=head x ∧
    gate (Triplet.flip x i)=(!gate x) := by
  rcases h with rfl|rfl <;>
    simp [tape,read,slots,size,head,front,gate,enable,wires,Triplet.flip]
  all_goals cases x 23 <;> cases x 26 <;> cases x 29 <;> decide

theorem program : ∀ j : Fin 10,
    queue true true j.val=
      (iterateSource CTS.next (CTS.initial Triplet.program input) j.val).tape := by
  decide +kernel

theorem source : ∀ a b : Bool,∀ j : Fin 10,j.val≤count a b →
    ((queue a b j.val=[] ↔ j.val=count a b) ∧
    (j.val<count a b →
      writes a b j.val=(decide (j.val%2=1) && (queue a b j.val).headD false &&
        (if j.val=1 then a else if j.val=3 then b else true)))) := by
  decide +kernel

end Rule30.Quick.Stop.Free.Port.Tandem
