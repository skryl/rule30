import Rule30.GridDelayDrift

/-!
The same pulse visits every packet of the periodic tail on one
unedited row. A pair of physical turns regenerates its direction
bit on each lap. The delay relative to a fixed clock grows or falls
by exactly one unit of 34 ticks per lap.
-/
namespace Rule30.Grid.DelayWord.Drift
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

def seed (x : Word) := 2969*(count x.length/34)+477*x.count true+number x
def balance (x : Word) (k : Nat) : Int :=
  if direction x then ↑(seed x)-↑k else ↑(seed x)+↑k

def clock (k : Nat) := 725+37740*k
def ray (k : Nat) : Int := -49104*↑k
def site (k : Nat) : Int := 725-11364*↑k
def arrival (x : Word) (k : Nat) := duration (program (visit x k)) false

theorem seed_time (x : Word) : ticks x+34*number x=34*seed x := by
  have h : count x.length%34=0 := by unfold count padding;omega
  unfold ticks seed
  omega

theorem schedule (x : Word) (k : Nat) :
    ↑(arrival x k)=(wait (direction x):Int)+37740*↑k+34*balance x k := by
  have a (u v : Script) : base (u++v)=base u+base v := by
    induction u with
    | nil => simp [base]
    | cons b u ih => rw [List.cons_append,base,base,ih,Nat.add_assoc]
  obtain ⟨v,p,_⟩ := input x
  obtain ⟨q,s,_,_,b⟩ := path (direction x) k
  rw [arrival,(Weave.read ..).2,visit,Balance.add,a,value_add,v,p,q,s,b,(dimensions x).2.2]
  have e := seed_time x
  unfold balance
  cases direction x <;> simp <;> omega

theorem update (x : Word) (k : Nat) :
    balance x (k+1)=balance x k+(if direction x then -1 else 1) := by
  unfold balance
  cases direction x <;> simp <;> omega

theorem placeAt (x : Word) (k : Nat) :
    ↑(width0 x)-↑(width (program (visit x k)))=ray k ∧
    offset (program (visit x k))%34=0 ∧
    state (program (visit x k)) false=direction x := by
  have v := (input x).1
  obtain ⟨q,_,w,p,_⟩ := path (direction x) k
  obtain ⟨e,r,_⟩ := dimensions x
  rw [(Weave.read ..).1,visit,value_add,v,q,show program (prelude x++route k)=
    program (prelude x)++program (route k) from List.flatMap_append,width_add,offset_add,w,p,e]
  unfold ray
  exact ⟨by omega,by omega,rfl⟩

theorem next (x : Word) (k : Nat) :
    Loaded (row x) (width0 x) (program (visit x k)++program lap) := by
  have a := complete x (k+1)
  rw [visit,route,←List.append_assoc,show program (prelude x++route k++lap)=
    program (prelude x++route k)++program lap from List.flatMap_append] at a
  exact a

theorem hot (x : Word) (k : Nat) :
    Hot (frame (row x) (arrival x k)) (ray k) (direction x) (program lap) := by
  have a := (next x k).cross ((exterior x _).2 (Int.le_refl _))
  rw [(placeAt x k).1,(placeAt x k).2.2] at a
  exact a

theorem controls (x : Word) (k : Nat) :
    let t := arrival x k
    let r := ray k
    frame (row x) t (r+1)=(!direction x) ∧
    frame (row x) (t+delay Block.turn (direction x)) (r-1242+1)=direction x := by
  have a := hot x k
  have v := a.2 1 (by decide)
  have b : program lap=Block.turn::program (tests true 7++tests false 5++[none]) := rfl
  rw [b] at a
  have p := a.step.2 1 (by decide)
  rw [←Ruler.add] at p
  have e (s : Bool) : (tip s).testBit 1=(!s) := by cases s <;> rfl
  dsimp only
  rw [e] at v
  rw [e,shift,Bool.not_not] at p
  exact ⟨v,p⟩

theorem forward (x : Word) (h : direction x=false) (n : Nat) :
    balance x n≥(n:Int) ∧ arrival x n=699+34*seed x+37774*n := by
  have a := schedule x n
  rw [balance,h,if_neg (by decide),show wait false=699 from rfl] at a
  rw [balance,h,if_neg (by decide)]
  omega

theorem backward (x : Word) (h : direction x=true) (n : Nat) :
    balance x n=(seed x:Int)-↑n ∧ arrival x n=725+34*seed x+37706*n := by
  have a := schedule x n
  rw [balance,h,if_pos rfl,show wait true=725 from rfl] at a
  rw [balance,h,if_pos rfl]
  omega

theorem positive (x : Word) (h : direction x=true) : 0<seed x := by
  have a : 0<x.length := by
    cases x with
    | nil => simp [direction,running] at h
    | cons => simp
  have b := large x.length
  have e := seed_time x
  unfold ticks count at e
  omega

end Rule30.Grid.DelayWord.Drift
