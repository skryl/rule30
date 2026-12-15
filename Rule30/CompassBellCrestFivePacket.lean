import Rule30.CompassBellCrestPivotPortRoute

/-!
Two 19-cell instructions permute a five-state word carried by the
actual Rule 30 orbit. Each instruction has a known pair trace at
its low edge for the first thirteen steps, independent of the state.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Five
open Ruler (frame)
open Restart (under realized)
open Turn (Present path pathStep)

inductive Q where
  | a | b | c | d | e
  deriving DecidableEq, Repr

def word : Q → Nat
  | .a => 6
  | .b => 22
  | .c => 12
  | .d => 19
  | .e => 11

def move (b : Bool) : Q → Q
  | .a => if b then .c else .b
  | .b => if b then .a else .c
  | .c => .d
  | .d => .e
  | .e => if b then .b else .a

def bit (q : Q) := (word q).testBit 0
def packet (b : Bool) := if b then 0x13b36 else 0x138db
def tone (b : Bool) (t : Nat) := ((if b then 0xe6636 else 0x339833) >>> (2*t))%4
def input (b : Bool) (q : Q) := (24,2^19*word q+packet b)

def paint (j : Int) (b : Bool) (y : Row) : Row := fun i =>
  if i<j-19 then under (tone b) (j-6) 13 y i else (packet b).testBit (i-(j-19)).toNat

def Prepared (x : Row) (j : Int) (q : Q) (b : Bool) (y : Row) :=
  Strip x j 5 (word q) ∧ ∀ i<j,x i=paint j b y i

set_option maxHeartbeats 5000000 in
theorem checked (b : Bool) (q : Q) :
    packet b < 2^19 ∧
    (∀t : Fin 13,2≤(path (input b q) t.val).1 ∧
      (path (input b q) t.val).2%4=tone b t.val) ∧
    5≤(path (input b q) 13).1 ∧
      (path (input b q) 13).2%32=word (move b q) := by
  cases b <;> cases q <;> decide +kernel

variable {x y : Row} {j : Int} {q : Q} {b : Bool}

theorem Prepared.path (p : Prepared x j q b y) (t : Nat) :
    Present x (j-19) t (path (input b q) t) := by
  apply pathStep
  rw [Present,Ruler.origin]
  have h : Strip x (j-19) 19 (packet b) := by
    intro i hi
    rw [p.2 _ (by omega),paint,if_neg (by omega),show (j-19+↑i-(j-19)).toNat=i by omega]
  exact Pace.join (l:=19) h p.1 (checked b q).1

theorem Prepared.next (p : Prepared x j q b y) :
    Strip (run x 13) (j-6) 5 (word (move b q)) ∧ ∀ i<j-6,run x 13 i=y i := by
  have z := (checked b q).2
  constructor
  · have g := p.path 13
    rw [Present] at g
    have h := g.trim (m:=5) (q:=word (move b q)) z.2.1 z.2.2
    intro i hi
    have r := h i hi
    rwa [frame,show j-19+↑i+↑(13:Nat)=j-6+↑i by omega] at r
  apply realized (t:=0) (d:=13) (c:=tone b)
  · intro i hi
    rw [run,p.2 _ (by omega),paint,if_pos (by omega)]
  intro t ht
  rw [Nat.zero_add,show j-6-↑(13:Nat)-↑(0:Nat)=j-19 by omega]
  obtain ⟨u,v⟩ := z.1 ⟨t,ht⟩
  have g := p.path t
  rw [Present] at g
  exact g.trim u v

end Rule30.HiddenTile.Difference.Pivot.Five
