import Rule30.BobbinLogicReturnPumpBound

/-! Neither eventual exhaustion nor perpetual survival on the original
binary five-appendant source has a context-free grammar. We exclude
Chomsky normal form on all nonempty words, so an optional rule for
the empty word has no bearing on the result. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
open HiddenTile.Ivy.Fifo (Word)
open Valuation (Run)
set_option Elab.async false

def outcome (b : Bool) (w : Word) := if b then exhausts w else ¬exhausts w

/-- Reverse just the two terminal choices for the complement. -/
def answer (b : Bool) (s : Valuation.Phase) (i : Tail.Trio.Site) :=
  if b then Valuation.result s i else !Valuation.result s i

def control (b : Bool) (d : Nat) :=
  Tail.Trio.Branch.compile Valuation.op Valuation.next (answer b) (d+1) .strip

def input (b : Bool) (d n : Nat) := Tail.Trio.tape (control b d) n

theorem flip (b : Bool) {d n : Nat} {s : Valuation.Phase} {v : Bool}
    (h : Run d s n v) :
    Tail.Trio.Branch.Ends Valuation.op Valuation.next (answer b)
      d s n (if b then v else !v) := by
  induction h with
  | stop h => exact .stop h
  | step h _ ih => exact .step h ih

theorem decision (b : Bool) {d n : Nat} {v : Bool}
    (h : Run (d+1) .strip n v) : outcome b (input b d n) ↔ v=true := by
  have g : exhausts (input b d n) ↔ (if b then v else !v)=true :=
    Tail.Trio.Branch.halts (flip b h)
  cases b <;> cases v <;> simp [outcome,g]

theorem raw (b : Bool) (d n : Nat) :
    input b d n=piece 0 (35*n) ++ (control b d).flatMap Gate.slot := by
  simp only [input,Tail.Trio.tape,Energy.literal,Tail.Trio.board,List.flatMap_append,blocks]
  rw [show (0:Digit).val=0 by rfl,List.replicate_zero,List.append_nil]

def Distinguishes {q : Nat} (g : Grammar q) (b : Bool) (d : Nat) :=
  ∀n v, 0<n → Run (d+1) .strip n v → (Parses g g.root (input b d n) ↔ v=true)

/-- One suffix, determined only by the state bound, defeats all
grammars with that many nonterminals, even on the two promises. -/
theorem fails {q : Nat} (g : Grammar q) (b : Bool) (d : Nat) (l : capacity q<5^d) :
    ¬Distinguishes g b d := by
  intro r
  let w := (control b d).flatMap Gate.slot
  let n := threshold q w.length
  let x : Node q := ⟨g.root,0,35*count d n,w⟩
  have t : n<count d n := tall d n
  have a := (r _ true (by omega : 0<count d n) (yes d n)).mpr rfl
  rw [raw] at a
  have z : Covers g x 0 := a
  have h : threshold q x.tail.length<x.span := by
    change n<35*count d n
    omega
  obtain ⟨e,p,k,f⟩ := pump z h
  obtain ⟨i,_,_,y⟩ := no d n e p (Nat.lt_of_le_of_lt k l)
  have u := f i
  change Parses g g.root (piece 0 (35*count d n+35*(e*i)) ++ w) at u
  rw [←Nat.mul_add] at u
  have v : Parses g g.root (input b d (count d n+e*i)) := by rw [raw];exact u
  exact Bool.false_ne_true ((r _ false (by omega) y).mp v)

/-- Chomsky normal form, with membership at the empty word unrestricted. -/
def ContextFree (L : Word → Prop) := ∃q, ∃g : Grammar q,
  ∀w, w≠[] → (Parses g g.root w ↔ L w)

theorem separate (b : Bool) : ¬ContextFree (outcome b) := by
  rintro ⟨q,g,h⟩
  apply fails g b (capacity q) (Nat.lt_pow_self (by decide))
  intro n v p a
  have e : input b (capacity q) n≠[] := by
    intro z
    have l := congrArg List.length z
    rw [raw,List.length_append,length,List.length_nil] at l
    omega
  exact (h _ e).trans (decision b a)

theorem exhaustion : ¬ContextFree exhausts := separate true
theorem survival : ¬ContextFree (fun w => ¬exhausts w) := separate false

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
