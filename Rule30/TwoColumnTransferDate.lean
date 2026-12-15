import Rule30.TwoColumnSheetPath

/-!
Six labels suffice for quadratic first halts. Their dates distinguish
all pairs of natural operands even before the Rule 30 trial offset.
-/
namespace Rule30.Two.Column.Path.Six
open Reach
open Ray (Table State)
open First (atStep)

def transfer : Table 5 := fun i =>
  if i=0 then .incX 1 else if i=1 then .decY 0 4 else
  if i=2 then .incY 3 else if i=3 then .decX 2 1 else
  if i=4 then .decX 3 5 else .halt

theorem pay {x y h : Nat} (a : atStep transfer ⟨4,x+y,0⟩ h) :
    atStep transfer ⟨1,x,y⟩ (h+2*y+1) := by
  induction y generalizing x with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero] at *
    exact Route.previous (by simp [stopped,transfer]) a
  | succ y ih =>
    rw [show h+2*(y+1)+1=h+2*y+1+1+1 by omega]
    refine Route.previous (by simp [stopped,transfer]) ?_
    simp [step,transfer]
    refine Route.previous (by simp [stopped,transfer]) ?_
    simp [step,transfer]
    exact ih (by rwa [show x+1+y=x+(y+1) by omega])

theorem spend {x y h : Nat} (a : atStep transfer ⟨1,0,x+y⟩ h) :
    atStep transfer ⟨3,x,y⟩ (h+2*x+1) := by
  induction x generalizing y with
  | zero =>
    simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] at *
    exact Route.previous (by simp [stopped,transfer]) a
  | succ x ih =>
    rw [show h+2*(x+1)+1=h+2*x+1+1+1 by omega]
    refine Route.previous (by simp [stopped,transfer]) ?_
    simp [step,transfer]
    refine Route.previous (by simp [stopped,transfer]) ?_
    simp [step,transfer]
    exact ih (by rwa [show x+(y+1)=x+1+y by omega])

def duration (n : Nat) := 2*(n*n)+n+1

theorem cycles (n : Nat) : atStep transfer ⟨4,n,0⟩ (duration n) := by
  induction n with
  | zero =>
    refine Route.previous (h:=0) (by simp [stopped,transfer]) ?_
    simp [atStep,iterateSource,stopped,step,transfer]
  | succ n ih =>
    have t := pay (x:=0) (y:=n) (h:=duration n) (by simpa using ih)
    have u := spend (x:=n) (y:=0) (h:=duration n+2*n+1) (by simpa using t)
    rw [show duration (n+1)=duration n+2*n+1+2*n+1+1 by
      simp only [duration,Nat.succ_mul,Nat.mul_succ];omega]
    refine Route.previous (by simp [stopped,transfer]) ?_
    simpa [step,transfer] using u

def date (x y : Nat) := duration (x+y+1)+2*y+2

theorem timed (x y : Nat) : atStep transfer ⟨0,x,y⟩ (date x y) := by
  refine Route.previous (h:=duration (x+y+1)+2*y+1) (by simp [stopped,transfer]) ?_
  have t := pay (x:=x+1) (y:=y) (h:=duration (x+y+1)) (by
    rw [show x+1+y=x+y+1 by omega];exact cycles _)
  simpa [step,transfer] using t

theorem ordered {x y u v : Nat} (g : x+y<u+v) : date x y<date u v := by
  have e := Nat.mul_le_mul (show x+y+2≤u+v+1 by omega) (show x+y+2≤u+v+1 by omega)
  rw [show (x+y+2)*(x+y+2)=(x+y+1)*(x+y+1)+(x+y+1)+(x+y+2) by
    rw [Nat.succ_mul (x+y+1),Nat.mul_succ (x+y+1)]] at e
  unfold date duration
  omega

theorem injective {x y u v : Nat} (g : date x y=date u v) : x=u ∧ y=v := by
  rcases Nat.lt_trichotomy (x+y) (u+v) with l|l|l
  · have := ordered l;omega
  · unfold date at g
    rw [l] at g
    omega
  have := ordered l;omega

theorem lower {b k : Nat} (v : 0<b) (g : complete (m:=5) 0 b k) :
    8*(b*b)+3≤k+4*b := by
  cases b with
  | zero => omega
  | succ b =>
    have l := g transfer ⟨0,b,b⟩ rfl ⟨by simp,by simp⟩ _ (timed b b)
    simp only [date,duration,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at l ⊢
    omega

end Rule30.Two.Column.Path.Six
