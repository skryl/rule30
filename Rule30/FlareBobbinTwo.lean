import Rule30.FlareBobbinLoad
import Rule30.ForwardLoomBobbinDepth

/-! All one-position FIFOs with at most two entries. A finite validator recognizes extinction, two-cycles and closed live families. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

abbrev Item := Fin 31

def symbol (r : Digit) (a : Fin 6) : Tape :=
  r::(if a.val<5 then [⟨a.val%5,by omega⟩] else [])

def data (j : Item) : Tape :=
  if j.val=30 then [] else
  symbol ⟨j.val/6%5,by omega⟩ ⟨j.val%6,by omega⟩

def init (q : Digit) (j : Item) : Memory := ⟨q,data j⟩

def idOf : Tape → Item
  | [] => 30
  | [r] => ⟨r.val*6+5,by omega⟩
  | r::a::_ => ⟨r.val*6+a.val,by omega⟩

theorem complete (w : Tape) (l : w.length≤2) : data (idOf w)=w := by
  cases w with
  | nil => rfl
  | cons r w =>
    cases w with
    | nil => exact (show ∀ r : Digit,data (idOf [r])=[r] by decide +kernel) r
    | cons a w =>
      have g : w=[] := by simp only [List.length_cons] at l;apply List.eq_nil_of_length_eq_zero;omega
      subst w
      exact (show ∀ r a : Digit,data (idOf [r,a])=[r,a] by decide +kernel) r a

theorem bounded (j : Item) : (data j).length≤2 := by decide +revert


def resolved (s : Memory) :=
  s.ones.isEmpty || (s.write==4 && s.ones.all (·!=3)) || decide (turns s 2=s)

theorem emptyTail (h : (turns s i).ones=[]) (t : Nat) : (turns s (i+t)).ones=[] := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Nat.add_succ,turns,ForwardLoom.Bobbin.Fifo.turn,ih]
                 rfl

theorem period (h : turns s 2=s) (t : Nat) : turns s (2*t)=s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ,ForwardLoom.Bobbin.Fifo.turns.add,ih,h]

theorem answer (h : resolved s=true) : drains s ↔ s.ones=[] := by
  constructor
  · rintro ⟨i,p⟩
    rw [resolved,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,
      List.isEmpty_iff,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
    rcases h with (e|⟨q,v⟩)|l
    · exact e
    · apply Classical.byContradiction
      intro a
      have m := ForwardLoom.Bobbin.Fifo.Depth.survives s.ones
        ⟨a,fun r e => bne_iff_ne.mp (v r e)⟩ i
      rw [←q] at m
      exact m p
    have m := emptyTail p i
    rw [show i+i=2*i by omega,period l] at m
    exact m
  exact fun e => ⟨0,e⟩


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two
