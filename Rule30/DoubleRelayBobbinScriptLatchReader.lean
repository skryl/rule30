import Rule30.DoubleRelayBobbinScriptLatchClock

/-! A streaming observer of actual high-command phases. Every command is processed. The numerical count records output events and cannot influence the control state. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

/-- A finite detector with an auxiliary tally of emitted pulses.
Only the bounded gap, the preceding comparison and one run bit are
consulted by the next transition. -/
structure Meter where
  gap : Nat
  previous : Bool
  hits : Nat
  deriving Repr

abbrev Reader := Bool × Meter

def init : Reader := (false,⟨0,false,0⟩)

def record (h : Nat) (m : Meter) (b : Bool) : Meter :=
  if b then
    let g := decide (m.gap=h+4)
    ⟨0,g,m.hits+if m.previous && g then 1 else 0⟩
  else ⟨min (h+5) (m.gap+1),m.previous,m.hits⟩

/-- On a high command, phases 2,3,6,7 arm the reader. The next high
at 0 or 1 counts a short-stage digit. A high at 4 or 5 closes the
current count. All subsequent highs of that same region are skipped. -/
def pop (h i : Nat) (m : Reader) : Reader :=
  if i%4≥2 then (false,m.2)
  else if m.1 then m else (true,record h m.2 (decide (4≤i)))

def input (h i : Nat) (b : Bool) (m : Reader) : Reader := if b then pop h i m else m

def parse (h : Nat) (i : Nat) (m : Reader) : Word → Reader
  | [] => m
  | b::w => parse h ((i+1)%8) (input h i b m) w

variable {q : CTS.Program}

def event (h : Nat) (x : CTS.Config q) (m : Reader) : Reader :=
  if x.tape.head?=some true then pop h x.phase.val m else m

def watch (h : Nat) (x : CTS.Config q) (m : Reader) : Nat → Reader
  | 0 => m
  | n+1 => watch h (CTS.next x) (event h x m) n

theorem watch_add (h : Nat) (x : CTS.Config q) (m : Reader) (i j : Nat) :
    watch h x m (i+j) = watch h (iterateSource CTS.next x i) (watch h x m i) j := by
  induction i generalizing x m with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,watch,watch,iterateSource,ih]

theorem pop_finite (h i : Nat) (m : Reader) (g : m.2.gap≤h+5) :
    (pop h i m).2.gap≤h+5 ∧
    m.2.hits≤(pop h i m).2.hits ∧ (pop h i m).2.hits≤m.2.hits+1 := by
  simp only [pop,record]
  split
  · simp [g]
  split
  · simp [g]
  split
  · dsimp only;split <;> omega
  simp [Nat.min_le_left]

theorem finite (h : Nat) (x : CTS.Config q) (m : Reader) (i : Nat) (g : m.2.gap≤h+5) :
    (watch h x m i).2.gap≤h+5 ∧ m.2.hits≤(watch h x m i).2.hits := by
  induction i generalizing x m with
  | zero => exact ⟨g,Nat.le_refl _⟩
  | succ i ih =>
    have a : (event h x m).2.gap≤h+5 ∧ m.2.hits≤(event h x m).2.hits := by
      rw [event]
      split
      · have b := pop_finite h x.phase.val m g
        exact ⟨b.1,b.2.1⟩
      exact ⟨g,Nat.le_refl _⟩
    rw [watch]
    have b := ih (CTS.next x) _ a.1
    exact ⟨b.1,Nat.le_trans a.2 b.2⟩

theorem monotone (h : Nat) (x : CTS.Config q) {i j : Nat} (l : i≤j) :
    (watch h x init i).2.hits≤(watch h x init j).2.hits := by
  have f := finite h x init i (by simp [init])
  conv => rhs;rw [← Nat.add_sub_of_le l,watch_add]
  exact (finite h _ _ _ f.1).2

theorem parse_front (h : Nat) (hq : q.size=8) (x : CTS.Config q)
    (m : Reader) (w t : Word) (e : x.tape=w++t) :
    watch h x m w.length=parse h x.phase.val m w := by
  induction w generalizing x m t with
  | nil => rfl
  | cons b w ih =>
    have l : (CTS.next x).tape=w++(if b then t++q.rules x.phase else t) := by
      rw [CTS.next,e,List.cons_append]
      cases b <;> simp
    have i : (CTS.next x).phase.val=(x.phase.val+1)%8 := by
      rw [CTS.next,e,List.cons_append]
      exact congrArg (fun n => (x.phase.val+1)%n) hq
    have u : event h x m=input h x.phase.val b m := by
      rw [event,e,List.cons_append];cases b <;> rfl
    rw [List.length_cons,watch,ih _ _ _ l,i,u,parse]

end Rule30.DoubleRelay.Bobbin.Script.Latch
