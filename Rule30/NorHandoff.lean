import Rule30.NorNetwork

/-!
A separate repeating layout on the very same one-site orbit.
A selector result drives two readers. The second reader's computed
answer supplies the selector of a new command pair. Varying the
first result or varying this intermediate answer selects the
same destination. Neither test changes the two new data bits.
-/
namespace Rule30.NorHandoff
open Counter Pulse Writeback BlockReturn Plan.Packed
open NorSweep (Gate)
open NorStream (toggle unchanged)
open NorStream.Section
open NorRouter (Input)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Early tests replace the first selector. Late tests replace
the second. The two tests are alternatives. x and y always
refer to the second command pair. -/
structure Choice where
  early : Bool
  data : Input

def Choice.source (u : Choice) := u.early && u.data.sel
def Choice.late (u : Choice) := !u.early && u.data.sel

abbrev Tests := Nat → Choice
def natural : Tests := fun _ => ⟨true,⟨true,true,false⟩⟩

def before (i : Nat) := 802+80*i
def start (i : Nat) := before i+1
def link (i : Nat) := start i+16
def addr (i : Nat) : Int := -1046 - 160*(i:Int)

theorem position (i : Nat) : addr i+2*↑(start i) = 560 := by
  unfold addr start before
  omega

theorem positions (i : Nat) : addr i+2*↑(link i) = 592 := by
  unfold link
  have := position i
  omega

namespace Table

def seed := orbit 802

def a (s : Bool) := alter (next seed) 594 s
def b (s : Bool) := evolve (a s) 16
def c (u : Choice) :=
  alter (alter (alter (b u.source) 592 (!u.data.x)) 596 (!u.data.y)) 605 u.late

theorem initial :
    seed.testBit 592 = true ∧ seed.testBit 593 = true ∧ seed.testBit 594 = true := by
  decide +kernel

theorem original (s : Bool) :
    (a s).testBit 574 = true ∧ (a s).testBit 583 = false ∧ (a s).testBit 594 = s := by
  decide +revert +kernel

theorem fanout (s : Bool) :
    (evolve (a s) 12).testBit 606 = true ∧ (evolve (a s) 12).testBit 607 = s ∧
    (evolve (a s) 12).testBit 608 = false ∧
    (evolve (a s) 15).testBit 603 = true ∧ (evolve (a s) 15).testBit 604 = s ∧
    (evolve (a s) 15).testBit 605 = false := by
  decide +revert +kernel

theorem link_bits (s : Bool) :
    (b s).testBit 592 = true ∧ (b s).testBit 596 = true ∧ (b s).testBit 605 = !s := by
  decide +revert +kernel

theorem installed (u : Choice) :
    (c u).testBit 592 = u.data.x ∧ (c u).testBit 596 = u.data.y ∧
    (c u).testBit 605 = !u.data.sel := by
  rcases u with ⟨e,⟨x,y,s⟩⟩
  decide +revert +kernel

theorem routed (u : Choice) :
    (evolve (c u) 16).testBit 627 = true ∧ (evolve (c u) 16).testBit 628 = u.data.high ∧
    (evolve (c u) 16).testBit 629 = false ∧
    (evolve (c u) 18).testBit 627 = true ∧ (evolve (c u) 18).testBit 628 = u.data.low ∧
    (evolve (c u) 18).testBit 629 = false := by
  rcases u with ⟨e,⟨x,y,s⟩⟩
  decide +revert +kernel

/-- The 80-tick schedule restores every bit of the 631-cell
section needed to begin again on a new set of addresses. -/
theorem reset (u : Choice) : evolve (c u) 63 &&& ones 631 = seed &&& ones 631 := by
  rcases u with ⟨e,⟨x,y,s⟩⟩
  decide +revert +kernel

end Table

def first (x : Row) (i : Nat) (u : Choice) :=
  toggle (cell x 1) (addr i+34) u.source

def second (x : Row) (i : Nat) (u : Choice) :=
  toggle (toggle (toggle (cell x 16) (addr i) (!u.data.x)) (addr i+4) (!u.data.y))
    (addr i+13) u.late

def prior (p : Tests) : Nat → Row
  | 0 => cell one 802
  | i+1 => cell (second (first (prior p i) i (p i)) i (p i)) 63

def source (p : Tests) (i : Nat) := first (prior p i) i (p i)
def state (p : Tests) (i : Nat) := second (source p i) i (p i)

theorem actual_prior (i : Nat) : prior natural i = cell one (before i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prior,ih]
    simp only [second,first,natural,Choice.source,Choice.late,Bool.not_true,
      Bool.and_false,NorStream.unchanged,← step_rows]
    rw [show before (i+1)=before i+(1+(16+63)) by unfold before;omega,Nat.add_assoc,Nat.add_assoc]

theorem actual_source (i : Nat) : source natural i = cell one (start i) := by
  rw [source,actual_prior]
  simp [first,natural,Choice.source,← step_rows,start]

theorem actual (i : Nat) : state natural i = cell one (link i) := by
  rw [state,actual_source]
  simp [second,natural,Choice.late,← step_rows,link]

private theorem first_covers {x : Row} {i : Nat}
    (h : Covers 631 x (before i) Table.seed) (u : Choice) :
    Covers 631 (first x i u) (start i) (Table.a u.source) := by
  have := position i
  unfold start at *
  exact h.step.toggle _ _ _ (by omega)

private theorem second_covers {x : Row} {i : Nat} (u : Choice)
    (h : Covers 631 x (start i) (Table.a u.source)) :
    Covers 631 (second x i u) (link i) (Table.c u) := by
  have pos := positions i
  unfold link at pos
  have a := (h.after 16).toggle (addr i) 592 (!u.data.x) (by omega)
  have b := a.toggle (addr i+4) 596 (!u.data.y) (by omega)
  exact b.toggle _ _ _ (by omega)

theorem invariant (p : Tests) (i : Nat) :
    Covers 631 (prior p i) (before i) Table.seed := by
  induction i with
  | zero => exact begins _ _
  | succ i ih =>
    have h := (second_covers (p i) (first_covers ih (p i))).after 63
    rw [show before (i+1)=link i+63 by unfold link start before;omega]
    exact h.reword (Table.reset _)

theorem begin_stage (p : Tests) (i : Nat) :
    Covers 631 (source p i) (start i) (Table.a (p i).source) :=
  first_covers (invariant p i) _

theorem next_stage (p : Tests) (i : Nat) :
    Covers 631 (state p i) (link i) (Table.c (p i)) :=
  second_covers _ (begin_stage p i)

end Rule30.NorHandoff
