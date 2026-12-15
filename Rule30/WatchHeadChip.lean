import Rule30.WatchHeadLiftRail

/-!
A programmable pulse. The marker is 010q1 in increasing site order.
Only the bit q varies. The next 243 cells carry an 86-cell
data field and a disjoint 157-cell opcode. The 233-cell pace card
delays its output according to q while preserving q.
-/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (beat drive belt Rail Quiet)

inductive Mode where
  | hold | invert | equal | both
  deriving DecidableEq, Repr

def Mode.act (m : Mode) (q d : Bool) : Bool :=
  match m with
  | .hold => q
  | .invert => !q
  | .equal => q == d
  | .both => q && d

inductive Card where
  | op (m : Mode) (d : Bool)
  | pace
  deriving DecidableEq, Repr

def Card.width : Card → Nat
  | .op _ _ => 243
  | .pace => 233

def Card.shift : Card → Nat
  | .op _ _ => 10
  | .pace => 7

def Card.duration (c : Card) (q : Bool) : Nat :=
  match c with
  | .op _ _ => 170
  | .pace => if q then 158 else 173

def Card.act (c : Card) (q : Bool) : Bool :=
  match c with
  | .op m d => m.act q d
  | .pace => q

def marker (q : Bool) := if q then 26 else 18
def unit (q : Bool) (x : Row) (j : Int) := Has x j 5 (marker q)

def phaseWord (w base top p : Nat) :=
  evolve (join 1 w base (belt top)) ((p+7)%15) &&& ones w

def program : Mode → Nat
  | .hold => 0x3fb877dbbd3e1d5e4a7c3aff1fb98c904885c32
  | .invert => 0x3fb877dbbd3cdd5e4a7c3aff1fb98c904885c32
  | .equal => 0x3fb864a87d11815e4a7cc8a656408c904885c32
  | .both => 0x3fb8e8a87d11815e4a7c3aff1fb98c904885c32

def datum : Bool → Nat
  | false => 0x3778b6cb11a5b94ff8e92a
  | true => 0x3778b6cb11a5fd642dd61a

def paceWord := 0x1bbc5b6588d2feb2046482442e3a4a87d11815e47b80696d642dd61a1fd

def opcode (m : Mode) (p : Nat) := phaseWord 157 (program m) 12 p
def payload (d : Bool) (p : Nat) := phaseWord 86 (datum d) 8 p

def Card.field (c : Card) (p : Nat) : Nat :=
  match c with
  | .op m d => join 1 157 (opcode m p) (payload d p)
  | .pace => phaseWord 233 paceWord 8 p

def Mode.site : Mode → Nat
  | .hold => 109
  | .invert => 106
  | .equal => 50
  | .both => 135

theorem Card.widths (c : Card) : 233≤c.width ∧ c.width≤243 := by cases c <;> simp [width]
theorem Card.durationBounds (c : Card) (q : Bool) :
    158≤c.duration q ∧ c.duration q≤173 := by cases c <;> cases q <;> simp [shift,duration]

theorem Card.strobe (c : Card) (q : Bool) :
    (8+c.shift+c.duration q)%15=8 := by cases c <;> cases q <;> simp [shift,duration]

theorem Card.samePhase (c : Card) {p r : Nat} (h : p%15=r%15) :
    c.field p=c.field r := by
  have e : (p+7)%15=(r+7)%15 := by omega
  cases c <;> simp only [field,opcode,payload,phaseWord,e]

theorem split {x : Row} {j : Int} {m : Mode} {d : Bool} {p : Nat}
    (h : Has x j 243 ((Card.op m d).field p)) :
    Has x j 157 (opcode m p) ∧ Has x (j+157) 86 (payload d p) := by
  change Has x j (157+86) (join 1 157 (opcode m p) (payload d p)) at h
  exact h.split

theorem unit.raw {x : Row} {j : Int} {q : Bool} (h : unit q x j) : x (j+3)=q :=
  (h 3 (by decide)).symm.trans (by cases q <;> decide)

theorem literal {x : Row} {j : Int} {m : Mode} {d : Bool}
    (h : Has x j 243 ((Card.op m d).field 8)) (v : Mode) :
    x (j+161)=d ∧ x (j+↑v.site)=decide (m=v) := by
  have tag : ∀ a b : Mode,∀ u : Bool,
      ((Card.op a u).field 8).testBit 161=u ∧
      ((Card.op a u).field 8).testBit b.site=decide (a=b) := by
    intro a b u;cases a <;> cases b <;> cases u <;> decide +kernel
  have r := tag m v d
  rw [h _ (by decide),h _ (by cases v <;> decide)] at r
  exact r

end Rule30.HeadChip
