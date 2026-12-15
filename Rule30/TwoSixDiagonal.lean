import Rule30.TwoSixSignal

/-!
Under iteration the next PC sits exactly on the diagonal. The k-th
row has k quiet letters followed by the whole k-th configuration.
The initial right suffix is uniformly zero.
-/
namespace Rule30.Two.Six.Signal
variable {Q : Type}

def initial (c : Config Q) := load (encode c)

theorem finite (c : Config Q) (i : Nat) (l : c.x+c.y+1≤i) :
    initial c (i+1)=zero := by
  have b : (input c.x c.y).length≤i := (width _ _) ▸ l
  have e : digit (Prime.pack c.x c.y) i=0 := by
    rw [← Six.initial,data,List.getElem?_eq_none b];rfl
  rw [initial,load,encode]
  simp only [e];rfl

theorem delayed (p : Q → Instr Q) (w : Tape Q) (k : Nat) :
    iterateSource (turn p) (delay w) k=delay (iterateSource (turn p) w k) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [iterateSource,commute,ih,iterateSource]

theorem full (p : Q → Instr Q) (c : Config Q) (k i : Nat) :
    iterateSource (turn p) (initial c) k (k+i)=initial (iterateSource (step p) c k) i := by
  induction k generalizing c with
  | zero => simp [iterateSource]
  | succ k ih =>
    rw [iterateSource,initial,instruction,delayed,Nat.succ_add,delay,iterateSource]
    exact ih _

theorem quiet (p : Q → Instr Q) (c : Config Q) (k i : Nat) (l : i<k) :
    iterateSource (turn p) (initial c) k i=zero := by
  induction k generalizing c i with
  | zero => omega
  | succ k ih =>
    rw [iterateSource,initial,instruction,delayed]
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ (by omega)

theorem label (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    iterateSource (turn p) (initial c) k k=.inl (iterateSource (step p) c k).pc :=
  full p c k 0

def accepts (p : Q → Instr Q) : Letter Q → Prop
  | .inl q => p q=.halt
  | .inr _ => False

theorem correct (p : Q → Instr Q) (c : Config Q) :
    Halts (step p) (stopped p) c ↔ ∃ k, accepts p (iterateSource (turn p) (initial c) k k) := by
  apply exists_congr
  intro k
  rw [label];rfl

end Rule30.Two.Six.Signal
