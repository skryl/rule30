import Rule30.BobbinLogicReturnCyclerMergeRun

/-!
A second collapse erases the distinction between 0 and 2 without
erasing either contribution. Reverse Euclidean subtraction programs
all positive pairs of weights. The inputs occur once and can be in
arbitrary order. No prime factorization of either weight is required.
-/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Merge
open Drift (Sends)
open Reel (ticks)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000

def sumPath : Tape := [0,2,4,4,4,4,4,4,3,2,4,4,4,1,3,4,4,1,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,1,1,4,4,4,4,4,4,4,4,4,1,0,4,4,4,3,3,2,4,4,4,4,4,4,3,3,2]
def left : Tape := [1,4,4,3,0]
def right : Tape := [1,4,0] ++ left

def Weights (s : Tape) (a b : Nat) :=
  Sends s [0] s (ticks 0 a) ∧ Sends s [2] s (ticks 0 b)

theorem add : Weights sumPath 1 1 := by
  constructor <;> apply Reel.sound <;> decide +kernel

def diagonal (a : Nat) := if a=1 then sumPath else sumPath ++ route (a-2)

theorem sameWeights {a : Nat} (ha : 0<a) : Weights (diagonal a) a a := by
  by_cases h : a=1
  · subst a
    exact add
  rw [diagonal,if_neg h]
  have g : Sends (route (a-2)) [0] (route (a-2)) (ticks 0 a) := by
    have g := scale (a-2)
    rw [show a-2+2=a from by omega] at g
    exact g
  exact ⟨add.1.thenRun g,add.2.thenRun g⟩

theorem sameLength (a : Nat) : (diagonal a).length ≤ 133+3*a := by
  unfold diagonal
  split
  · rw [show sumPath.length=65 from rfl]
    omega
  · rw [List.length_append,duration,show sumPath.length=65 from rfl]
    omega

theorem east {s : Tape} {a b : Nat} (g : Weights s a b) : Weights (left++s) a (a+b) := by
  have x : Sends left [0] left [0] := ⟨rfl,rfl⟩
  have y : Sends left [2] left [0,2] := ⟨rfl,rfl⟩
  unfold Weights
  rw [Reel.ticks_add]
  exact ⟨x.thenRun g.1,y.thenRun (g.1.join g.2)⟩

theorem west {s : Tape} {a b : Nat} (g : Weights s a b) : Weights (right++s) (a+b) a := by
  have x : Sends right [0] right [0,2] := ⟨rfl,rfl⟩
  have y : Sends right [2] right [0] := ⟨rfl,rfl⟩
  unfold Weights
  rw [Reel.ticks_add]
  exact ⟨x.thenRun (g.1.join g.2),y.thenRun g.1⟩

def reduce : Nat → Nat → Nat → Tape
  | 0,_,_ => []
  | k+1,a,b =>
    if a=b then diagonal a
    else if a<b then left ++ reduce k a (b-a)
    else right ++ reduce k b (a-b)

theorem reduction {a b k : Nat} (ha : 0<a) (hb : 0<b) (hk : a+b≤k) :
    Weights (reduce k a b) a b ∧ (reduce k a b).length ≤ 133+8*(a+b) := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    rw [reduce]
    split
    · subst b
      exact ⟨sameWeights ha,by have := sameLength a; omega⟩
    split
    · have g := ih ha (b:=b-a) (by omega) (by omega)
      have e := east g.1
      rw [show a+(b-a)=b from by omega] at e
      rw [List.length_append,show left.length=5 from rfl]
      exact ⟨e,by omega⟩
    · have g := ih hb (b:=a-b) (by omega) (by omega)
      have e := west g.1
      rw [show b+(a-b)=a from by omega] at e
      rw [List.length_append,show right.length=8 from rfl]
      exact ⟨e,by omega⟩

def plan (a b : Nat) : Tape := [0,0] ++ reduce (a+b) a b

theorem planned {a b : Nat} (ha : 0<a) (hb : 0<b) :
    Weights (plan a b) a b ∧ (plan a b).length ≤ 135+8*(a+b) := by
  obtain ⟨g,h⟩ := reduction ha hb (Nat.le_refl _)
  have x : Sends [0,0] [0] [0,0] [0] := ⟨rfl,rfl⟩
  have y : Sends [0,0] [2] [0,0] [2] := ⟨rfl,rfl⟩
  exact ⟨⟨x.thenRun g.1,y.thenRun g.2⟩,by rw [plan,List.length_append,
    show ([0,0] : Tape).length=2 from rfl]; omega⟩

def score (a b : Nat) : List Bool → Nat
  | [] => 0
  | p::v => (if p then a else b) + score a b v

theorem sum {s : Tape} {a b : Nat} (h : Weights s a b) (v : List Bool) :
    Sends s (letters v) s (ticks 0 (score a b v)) := by
  induction v with
  | nil => exact Sends.empty _
  | cons p v ih =>
    rw [letters,score,Reel.ticks_add]
    cases p
    · exact h.2.join ih
    · exact h.1.join ih

theorem linear {s : Tape} {a b : Nat} (h : Weights s a b) (x y : Nat) :
    Sends s (pair x y) s (ticks 0 (b*x+a*y)) := by
  rw [Reel.ticks_add,ticks,ticks,Action.rep.mul,Action.rep.mul]
  exact Sends.join (Scale.copies h.2 x) (Scale.copies h.1 y)

theorem binary {a b : Nat} (ha : 0<a) (hb : 0<b) (x y : Nat) (q : Digit) (l r : Tape) :
    let s := plan a b
    let w := Energy.literal 0 (frame s q l (pair x y) r)
    Fifo.read w (stamp w s.length)=⟨q,l++ticks 0 (b*x+a*y)++r⟩ := by
  dsimp only
  rw [Fifo.exact,Energy.install]
  exact project (s:=plan a b) rfl (linear (planned ha hb).1 x y) q l r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Merge
