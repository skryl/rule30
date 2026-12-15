import Rule30.CompassBellCrestPivotPortDock

/-!
A seven-tick literal two-entry lookup. Three independently
changeable cells occupy the physical positions j−7, j−4 and j.
The entire lower pair path is independent of all three cells.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Port
open Ruler (frame)
open Restart (under realized)
open Pace (roll)

structure Card where
  first : Bool
  second : Bool
  deriving DecidableEq

def Card.use (c : Card) (s : Bool) := answer c.first c.second s
def Card.flip (c : Card) (l r : Bool) : Card := ⟨c.first ^^ l,c.second ^^ r⟩
def Card.bits (c : Card) := 64+128*(!c.second).toNat+1024*c.first.toNat
def Card.input (c : Card) (s : Bool) := 2^14*s.toNat+c.bits
def tone (t : Nat) := (0xcc0 >>> (2*t))%4

def paint (j : Int) (c : Card) (y : Row) : Row := fun i =>
  if i<j-14 then under tone (j-7) 7 y i else c.bits.testBit (i-(j-14)).toNat

def Prepared (x : Row) (j : Int) (s : Bool) (c : Card) (y : Row) :=
  x j=s ∧ ∀ i<j,x i=paint j c y i

def edit (x : Row) (j : Int) (l r f : Bool) : Row := fun i =>
  x i ^^ (if i=j-4 then l else if i=j-7 then r else if i=j then f else false)

variable {x y : Row} {j : Int} {s : Bool} {c : Card}

theorem checked (c : Card) (s : Bool) :
    c.bits<2^14 ∧ c.bits.testBit 10=c.first ∧ c.bits.testBit 7=(!c.second) ∧
    (∀t : Fin 7, roll (c.input s) t.val%4=tone t.val) ∧
    (roll (c.input s) 7).testBit 0=c.use s := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> cases s <;> decide +kernel

theorem toggled (c : Card) : ∀l r,∀i : Fin 14,
    (c.bits.testBit i.val ^^ (if i.val=10 then l else if i.val=7 then r else false))=
    (c.flip l r).bits.testBit i.val := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> decide +kernel

theorem Prepared.packet (p : Prepared x j s c y) : Strip x (j-14) 14 c.bits := by
  intro i hi
  rw [p.2 _ (by omega),paint,if_neg (by omega),show (j-14+↑i-(j-14)).toNat=i by omega]

theorem Prepared.cells (p : Prepared x j s c y) :
    x (j-4)=c.first ∧ x (j-7)=(!c.second) ∧ x j=s := by
  have z := checked c s
  rw [show j-4=j-14+↑(10:Nat) by omega,show j-7=j-14+↑(7:Nat) by omega]
  exact ⟨(p.packet 10 (by decide)).trans z.2.1,
    (p.packet 7 (by decide)).trans z.2.2.1,p.1⟩

theorem Prepared.variants (p : Prepared x j s c y) (l r f : Bool) :
    Prepared (edit x j l r f) j (s ^^ f) (c.flip l r) y := by
  constructor
  · rw [edit,p.1,if_neg (by omega),if_neg (by omega),if_pos rfl]
  intro i hi
  rw [edit,p.2 _ hi,paint,paint,if_neg (show i≠j by omega)]
  split
  · rw [if_neg (by omega),if_neg (by omega),Bool.xor_false]
  simp only [show (i=j-4)=((i-(j-14)).toNat=10) by apply propext;omega,
      show (i=j-7)=((i-(j-14)).toNat=7) by apply propext;omega]
  exact toggled c l r ⟨(i-(j-14)).toNat,by omega⟩

theorem Prepared.path (p : Prepared x j s c y) (t : Nat) :
    Strip (frame x t) (j-14) (15-2*t) (roll (c.input s) t) := by
  induction t with
  | zero =>
    have h : Strip x j 1 s.toNat := by
      intro i hi
      rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,p.1]
      cases s <;> decide
    rw [Ruler.origin,roll]
    exact Pace.join (l:=14) p.packet h (checked c s).1
  | succ t ih =>
    rw [roll,show 15-2*(t+1)=15-2*t-2 by omega]
    exact ih.next

theorem Prepared.next (p : Prepared x j s c y) :
    run x 7 (j-7)=c.use s ∧ ∀ i<j-7,run x 7 i=y i := by
  have z := (checked c s).2.2.2
  constructor
  · have g := p.path 7 0 (by decide)
    rwa [frame,show j-14+↑(0:Nat)+↑(7:Nat)=j-7 by omega,z.2] at g
  apply realized (t:=0) (d:=7) (c:=tone)
  · intro i hi
    rw [run,p.2 _ (by omega),paint,if_pos (by omega)]
  intro t ht
  rw [Nat.zero_add,show j-7-↑(7:Nat)-↑(0:Nat)=j-14 by omega]
  exact (p.path _).trim (by omega) (z.1 ⟨t,ht⟩)

end Rule30.HiddenTile.Difference.Pivot.Port
