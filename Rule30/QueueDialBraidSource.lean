import Rule30.QueueDialBraid

/-! Both source bits take part in the last generated word.
A lone high gives 010. Zero or two highs leave a productive cycle.
All four runs have the same command count up to the comparison. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Compass.Pulse (Word)
open Flare.Focus.Path (live plus)
open Square (machine)

def cost : Nat → Nat
 | 0 => 0
 | n+1 => size (n+1)+cost n

def count (n : Nat) := cost n+10
def start (n : Nat) (x y : Bool) := CTS.initial machine (tape n x y)
def state (n : Nat) (x y : Bool) := iterateSource CTS.next (start n x y)
def strobe (n : Nat) (x y : Bool) := Binary.elapsed machine (tape n x y)
def index (n : Nat) (d : Nat) := count n+d
def word (d : Nat) := List.replicate (2-d) false
def tick (n : Nat) (x y : Bool) (d : Nat) := strobe n x y (index n d)

variable (n : Nat) (x y : Bool)

theorem long : (tape n x y).length+2≤count n := by
  rw [width,count]
  cases n
  · exact Nat.le_refl _
  rw [cost];omega

theorem many : 2*n≤cost n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : 2≤size (n+1) := by
      rw [size,tape,List.length_append,show Ladder.pair.length=2 from rfl]
      omega
    rw [cost]
    omega

theorem suffix (i : Nat) : state n x y (cost n+i)=state 0 x y i := by
  induction n with
  | zero => rw [cost,Nat.zero_add]
  | succ n ih =>
    have g : state (n+1) x y (size (n+1))=start n x y := round n x y
    rw [cost,Nat.add_assoc,state,plus,←state,g]
    exact ih

theorem generated :
    (state n x y (cost n+8)).tape=
      List.replicate (x.toNat+y.toNat) false ++ [true,false] := by
  rw [suffix]
  cases x <;> cases y <;> rfl

theorem compare : (state n x y (count n)).tape=[x==y,false] := by
  rw [count,suffix]
  cases x <;> cases y <;> rfl

theorem terminal (q : x≠y) (d : Nat) (l : d≤2) :
    (state n x y (index n d)).tape=word d := by
  rw [index,count,Nat.add_assoc,suffix]
  have g : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases g with rfl|rfl|rfl <;> cases x <;> cases y <;> simp at q <;> rfl

theorem cycle (i : Nat) :
    (state n x x (count n+2*i)).tape=[true,false] ∧
    (state n x x (count n+2*i+1)).tape=[false,true,false] := by
  have h : state n x x (count n)=Square.state false false 2 := by
    rw [count,suffix];cases x <;> rfl
  rw [Nat.add_assoc,state,plus,←state,h,state,plus,←state,h,
      Square.state,←plus,←plus,←Nat.add_assoc]
  exact Square.cycle false i

private theorem persists {s : CTS.Config machine} (q : CTS.halted s) (n : Nat) :
    CTS.halted (iterateSource CTS.next s n) := by
  have e : CTS.next s=s := by
    cases s with
    | mk p w =>
      change w=[] at q
      rw [q];rfl
  induction n with
  | zero => exact q
  | succ n ih => rw [iterateSource,e];exact ih

theorem forever (i : Nat) : ¬CTS.halted (state n x x i) := by
  intro h
  have g := persists h (count n+i)
  rw [state,←plus,show i+(count n+i)=count n+2*i by omega] at g
  change (state n x x (count n+2*i)).tape=[] at g
  rw [(cycle n x i).1] at g
  contradiction

theorem before : live machine (tape n x y) (index n 2) := by
  by_cases q : x=y
  · subst y;exact fun i _ => forever n x i
  intro i l h
  have g := persists h (index n 1-i)
  rw [Flare.Focus.Path.state,←plus,show i+(index n 1-i)=index n 1 by unfold index at *;omega] at g
  change (state n x y (index n 1)).tape=[] at g
  rw [terminal n x y q 1 (by decide)] at g
  contradiction

theorem answer : Halts CTS.next CTS.halted (start n x y) ↔ x≠y := by
  constructor
  · rintro ⟨i,h⟩ rfl
    exact forever n x i h
  intro q
  exact ⟨_,terminal n x y q 2 (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
