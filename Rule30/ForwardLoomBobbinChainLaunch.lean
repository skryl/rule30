import Rule30.ForwardLoomBobbinChainEnd

/-! The generation dates are measured on each actual source
trajectory. Each marked high appends a full five-symbol record. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chain
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Action (value write)

def first (x : Bool) := if x then 1031 else 1035
def second (x y : Bool) := (if x then 1195 else 1175)+y.toNat
def third (x y : Bool) :=
  if x then (if y then 1360 else 1366) else (if y then 1256 else 1286)

def data (x y : Bool) (n t : Nat) (b : Bool) :=
  span (initial x y) n=t ∧ phase t=value b ∧ (row x y n).head?=some true

instance (x y : Bool) (n t : Nat) (b : Bool) : Decidable (data x y n t b) := by
  unfold data
  infer_instance

theorem witness (x y : Bool) :
    data x y 1 (first x) x ∧ data x y 3 (second x y) y ∧
    data x y 5 (third x y) (both x y) := by
  cases x <;> cases y <;> decide +kernel

def Report (w : Word) (t : Nat) (b : Bool) :=
  ∃v,line source w t=true::v ∧ line source w (t+1)=v++write b

theorem data.live {x y b : Bool} {n t : Nat} (h : data x y n t b) :
    date x y n=t ∧ line source (tape x y) t=true::(row x y n).tail ∧
      line source (tape x y) (t+1)=(row x y n).tail++write b := by
  obtain ⟨e,a,f⟩ := h
  have r : table source t=write b := by
    change birth (phase t)=_
    rw [a];cases b <;> rfl
  have g := atRow x y n
  rw [atTime,e] at g
  have b0 : row x y n=true::(row x y n).tail := by
    cases v : row x y n with
    | nil => rw [v] at f;contradiction
    | cons p u =>
      rw [v] at f
      have : p=true := Option.some.inj f
      subst p
      rfl
  rw [atTime,e,tick,g,r]
  exact ⟨rfl,b0,congrArg (takeOne (write b)) b0⟩

theorem data.marked {x y b : Bool} {n t : Nat} (h : data x y n t b) :
    Report (tape x y) t b := ⟨_,h.live.2⟩

theorem generated (x y : Bool) :
    first x<second x y ∧ second x y<third x y ∧
    Report (tape x y) (first x) x ∧ Report (tape x y) (second x y) y ∧
    Report (tape x y) (third x y) (both x y) := by
  obtain ⟨a,b,c⟩ := witness x y
  refine ⟨?_,?_,a.marked,b.marked,c.marked⟩ <;> cases x <;> cases y <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Chain
