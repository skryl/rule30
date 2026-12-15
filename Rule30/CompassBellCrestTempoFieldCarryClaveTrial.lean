import Rule30.CompassBellCrestTempoFieldCarryClaveGuarded

/-! Diagnostic changes are made after sampling, at sites zero and one on the two consecutive ticks of a selected test. There are no changes on an ordinary run. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


abbrev Edits := Nat → Bool × Bool
def editAt (d : Edits) (t : Nat) : Bool × Bool :=
  if t%14=10 then d (t/14) else (false,false)
def updated (w : Word) (d : Edits) (j : Nat) := (symbol w j ^^ (d j).1) ^^ (d j).2
def delivered (w : Word) (d : Edits) (t : Nat) := (letter w t ^^ (editAt d t).1) ^^ (editAt d t).2

def prep (x : Row) (d : Edits) : Nat → Row
  | 0 => x
  | t+1 => alter (Rule30.step (alter (prep x d t) 0 (editAt d t).1)) 1 (editAt d t).2

def trial (x : Row) (d : Edits) : Nat → Row
  | 0 => x
  | t+1 => Rule30.step (alter (prep x d t) 0 (editAt d t).1)

def diagnostic (w : Word) (d : Edits) := trial (guarded.row w) d
def free (w : Word) (d : Edits) (j : Nat) := ∀i,i<j → updated w d i=false

variable {w : Word} {t k j i : Nat} {x : Row} {d : Edits}

theorem atZero (h : t%14=10) (w : Word) :
    ideal w t (-1)=true ∧ ideal w t 1=true := by
  have q : run base t 1=true := (raw t 1 (by decide)).trans (by
    rw [show phase t=0 by unfold phase;omega];decide)
  have b : run base (t+1) 0=false := (raw (t+1) 0 (by decide)).trans (by
    rw [show phase (t+1)=1 by unfold phase;omega];decide)
  refine ⟨?_,(east w t 1 (by decide)).trans q⟩
  change track w (0+2) t=true
  rw [track,track,track,track,b,q,letter,if_neg (by omega)]
  simp

theorem changed (a : x (-1)=true) (b : x 1=true) (e : Bool) :
    Rule30.step (alter x 0 e)=alter (Rule30.step x) 1 e := by
  funext i
  by_cases l : i= -1
  · subst i;simp [Rule30.step,localRule,alter,a]
  by_cases g : i=0
  · subst i;simp [Rule30.step,localRule,alter,b]
  by_cases q : i=1
  · subst i
    simp [Rule30.step,localRule,alter,b]
  simp [Rule30.step,alter,if_neg (by omega : ¬i-1=0),if_neg g,if_neg q,if_neg (by omega : ¬i+1=0)]

theorem altered (w : Word) (d : Edits) (t : Nat) :
    Rule30.step (alter (ideal w t) 0 (editAt d t).1)=
      alter (ideal w (t+1)) 1 (letter w t ^^ (editAt d t).1) := by
  by_cases g : t%14=10
  · rw [changed (atZero g w).1 (atZero g w).2,carried,cancel]
  simp [editAt,g,unchanged,carried]

theorem restored (w : Word) (d : Edits) (h : ∀i,i<t → delivered w d i=false) :
    prep (ideal w 0) d t=ideal w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [prep,ih (fun i l => h _ (by omega)),altered,cancel,
      show ((letter w t ^^ (editAt d t).1) ^^ (editAt d t).2)=false from h t (by omega),unchanged]

theorem deliver (w : Word) (d : Edits) (j : Nat) :
    delivered w d (tick j)=updated w d j := by
  rw [delivered,editAt,if_pos (by unfold tick;omega),atTick,show tick j/14=j by unfold tick;omega]
  rfl

theorem earlier (h : free w d j) (p : t<tick j) : delivered w d t=false := by
  by_cases e : t%14=10
  · have a := deliver w d (t/14)
    rw [show tick (t/14)=t by unfold tick;omega,h _ (by unfold tick at p;omega)] at a
    exact a
  simp [delivered,letter,editAt,e]

theorem unedited (x : Row) : trial x (fun _ => (false,false))=run x := by
  have a (t : Nat) : prep x (fun _ => (false,false)) t=run x t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [prep,ih,run,editAt,unchanged]
  funext t
  cases t <;> simp [trial,run,editAt,unchanged,a]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
