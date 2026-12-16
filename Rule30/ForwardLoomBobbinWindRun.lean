import Rule30.ForwardLoomBobbinWind
import Rule30.ForwardLoomBobbinScaleCode

/-! Both trials on one literal finite input. The controller and
repetition count depend on the chosen number of sweeps alone. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wind
open Action (act below rep)
open Spool (family)

def change : Tape := [3,3,3,3,0]
def undo : Tape := [0,0,0,0,3]
def count (n : Nat) := 2+4*n
def stock (w : Tape) (n : Nat) := rep w (5^count n)
def pairTape (w : Tape) (n : Nat) :=
  stock w n ++ change ++ stock w n ++ undo
def input (w : Tape) (n : Nat) :=
  Spool.input (Scale.code 4 (route false n) [] ++ pairTape w n)

theorem length (b : Bool) (n : Nat) : (route b n).length=count n := by
  have f : (Spool.train n).length=4*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Spool.train,rep,List.length_append,←Spool.train,ih,Nat.mul_succ,Nat.add_comm]
      rfl
  rw [route,List.length_append,f]
  cases b <;> rfl

theorem fix (b : Bool) (w : Tape) (n : Nat) :
    act (stock w n) (route b n)=route b n := Action.order _ _ _ (length b n)

theorem swap (n : Nat) :
    act change (route false n)=route true n ∧ act undo (route true n)=route false n := by
  have a : act change (first false)=first true ∧ below change (first false)=[] := by decide
  have b : act undo (first true)=first false ∧ below undo (first true)=[] := by decide
  rw [route,route,Action.extend,Action.extend,a.1,a.2,b.1,b.2,Action.none]
  exact ⟨rfl,rfl⟩

theorem finish (b : Bool) (n : Nat) :
    below (if b then undo else change) (route b n)=[] := by
  have h : below (if b then undo else change) (first b)=[] := by cases b <;> decide
  rw [route,Action.below.append,h]
  generalize Spool.train n=s
  induction s with
  | nil => rfl
  | cons p s ih => exact ih

theorem closes (w : Tape) (n : Nat) : act (pairTape w n) (route false n)=route false n := by
  simp only [pairTape,Action.append,fix,(swap n).1,(swap n).2]

theorem both (w : Tape) (n : Nat) :
    (Spool.tape (input w n) (count n)).ones=
      below (stock w n) (route false n)++below (stock w n) (route true n) := by
  have a : below change (route false n)=[] := finish false n
  have b : below undo (route true n)=[] := finish true n
  rw [input,Spool.launch,←length false n,(Scale.written ..).run (closes _ _)]
  change below (pairTape w n) (route false n)=_
  simp only [pairTape,Action.below.product,Action.append,fix,(swap n).1,a,b,List.append_nil]

theorem seen (w : Tape) (n : Nat) (b : Bool) :
    ∃u v,(Spool.tape (input w n) (count n)).ones=u++below w (route b n)++v := by
  have f (q : Bool) : ∃z,below (stock w n) (route q n)=below w (route q n)++z := by
    have g : 0<5^count n := Nat.pow_pos (by decide)
    obtain ⟨k,a⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt g)
    rw [stock,a,rep,Action.below.product]
    exact ⟨_,rfl⟩
  rw [both]
  cases b
  · obtain ⟨z,e⟩ := f false
    rw [e,List.append_assoc]
    exact ⟨[],_,rfl⟩
  obtain ⟨z,e⟩ := f true
  rw [e,←List.append_assoc]
  exact ⟨_,z,rfl⟩

theorem actual {w : Tape} (h : live w) :
    ∃r,Spool.safe true [r] ∧ ∀n,∃u v,
      (Spool.tape (input w n) (count n)).ones=u++family [r] n++v ∧
      2^n≤(family [r] n).length := by
  obtain ⟨b,r,a,f⟩ := expand h
  refine ⟨r,a,?_⟩
  intro n
  obtain ⟨x,y,e⟩ := seen w n b
  obtain ⟨z,g,k⟩ := f n
  refine ⟨x,z++y,?_,k⟩
  rw [e,g,List.append_assoc,List.append_assoc,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Wind
