import Rule30.QuickLifetimeAutomatic

/-!
Both operands are present at every cue on this ordinary physical
orbit. Site 8 is the accumulator and the complement of site 10 is
the command. Their first values are independent. Thereafter the
command equals the accumulator.
-/
namespace Rule30.Quick.Seven.Life.Preload
open Lifetime (states)

def operand (u : Row) := !(u 10)
def gap (u : Row) := latency (u 8) (operand u)
def Live (u : Row) := Port u ∨ ∃ (a b : Bool) (x : Nat),
  x%65536=pattern a b ∧ u=run (initial x) (first a)

private theorem command : ∀ a b : Bool, ∀ i : Fin (cells a b (first a)).size,
    ((cells a b (first a)).get i.val).testBit 9=(!b) := by
  decide +kernel

private theorem standard : ∀ a : Bool, ∀ i : Fin (states a (moment a)).size,
    ((states a (moment a)).get i.val).testBit 9=a := by
  decide +kernel

variable {x : Nat} {a b : Bool} {u : Row}

theorem data (e : x%65536=pattern a b) :
    let z := run (initial x) (first a)
    Cue z ∧ z 8=a ∧ operand z=b := by
  have v := scan e (sizes a b).2.1
  refine ⟨v.1.mpr rfl,v.2 rfl,?_⟩
  obtain ⟨⟨i,g⟩,q⟩ := follow (d:=first a) e (by have := sizes a b;omega)
  rw [q]
  have p := command a b i
  rw [←g,←Agree.truncate _ 16 9 (by decide)] at p
  change (!(word x (first a)).testBit 9)=b
  rw [p,Bool.not_not]

theorem feedback (h : Port u) : operand u=u 8 := by
  obtain ⟨v,q⟩ := h
  rw [(marked q).2]
  obtain ⟨y,⟨i,g⟩,rfl⟩ := q
  have p := standard v i
  rw [←g,←Agree.truncate _ 16 9 (by decide)] at p
  change (!y.testBit 9)=(!v)
  rw [p]

theorem execute (h : Live u) :
    Cue u ∧ NextCue u (gap u) ∧ Port (run u (gap u)) ∧
    run u (gap u) 8=Quick.nand (u 8) (operand u) := by
  rcases h with q | ⟨v,w,y,e,rfl⟩
  · rw [gap,feedback q,Quick.nand,Bool.and_self]
    exact ⟨(identified q).1,natural q⟩
  obtain ⟨s,t,p⟩ := data e
  rw [gap,t,p]
  have m := (autonomous e).2.2.2
  exact ⟨s,m.1,m.2.2,m.2.1⟩

def elapsed (u : Row) : Nat → Nat
  | 0 => 0
  | k+1 => elapsed u k+gap (run u (elapsed u k))

theorem valid (h : Live u) (k : Nat) : Live (run u (elapsed u k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [elapsed,run_add]
    exact Or.inl (execute ih).2.2.1

theorem ongoing (h : Live u) (k : Nat) :
    let z := run u (elapsed u k)
    let t := elapsed u (k+1)-elapsed u k
    Cue z ∧ t=latency (z 8) (operand z) ∧ NextCue z t ∧
    run u (elapsed u (k+1)) 8=Quick.nand (z 8) (operand z) := by
  obtain ⟨p,q,_,s⟩ := execute (valid h k)
  dsimp only
  rw [elapsed,Nat.add_sub_cancel_left,run_add]
  exact ⟨p,rfl,q,s⟩

theorem later (h : Live u) (k : Nat) :
    let z := run u (elapsed u (k+1))
    operand z=z 8 := by
  dsimp only
  rw [elapsed,run_add]
  exact feedback (execute (valid h k)).2.2.1

theorem length (u : Row) (k : Nat) : 3*k≤elapsed u k ∧ elapsed u k≤27*k := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih =>
    have q : 3≤gap (run u (elapsed u k)) ∧ gap (run u (elapsed u k))≤27 := delays _ _
    rw [elapsed]
    omega

end Rule30.Quick.Seven.Life.Preload
