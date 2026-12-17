import Rule30.GridDelayFiveRoute

/-!
The jumps do not encode an arbitrary infinite computation. Each step
adds the least nonzero binary digit of the absolute tick. After
finitely many skips there are only consecutive levels. The physical
read and its counterfactual response still hold at every such level.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

theorem classified {t n : Nat} {i r : Int} (h : move (frame seed t) i n r) :
    ∃ j k m,i=tap j ∧ r=tap k ∧ j<k ∧ t=period j*(2*m+1) ∧ n=period j := by
  obtain ⟨j,m,rfl,rfl⟩ := (active_iff t i).mp h.1
  obtain ⟨k,p,g⟩ := jump j m
  have d := determinate h g
  exact ⟨j,k,m,rfl,d.2.2,p,rfl,d.2.1⟩

theorem adjacent (j : Nat) :
    move (frame seed (period j)) (tap j) (period j) (tap (j+1)) := by
  have e (i : Nat) : frame seed (period i)=epoch i (2*0+1) := by
    rw [epoch,show (2*0+1:Nat)=1 by rfl,Nat.mul_one,period]
  refine ⟨by rw [e];exact fires _ _,by rw [e];exact first_return _ _,?_⟩
  rw [←Ruler.add,←Nat.mul_two,period,Nat.mul_assoc,←Nat.pow_succ]
  change active (frame seed (period (j+1))) (tap (j+1))
  rw [e]
  exact fires _ _

theorem halve {j k m n : Nat} (h : move (epoch j (2*m+1)) (tap j) n (tap k)) :
    ∃ b,period j*(2*m+1)+n=period k*(2*b+1) ∧ 2*b≤m := by
  obtain ⟨v,b,e⟩ := split (m+1) (by omega)
  have p : 2*b+1≤m+1 := by
    rw [e]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have z : period j*(2*m+1)+period j=period (j+1+v)*(2*b+1) := by
    rw [←Nat.mul_succ,show (2*m+1).succ=2*(m+1) by omega,e,period,period,
      Nat.pow_add,Nat.pow_succ]
    simp only [Nat.mul_assoc]
  have a : move (epoch j (2*m+1)) (tap j) (period j) (tap (j+1+v)) := by
    refine ⟨h.1,first_return _ _,?_⟩
    change active (frame (frame seed (period j*(2*m+1))) (period j)) _
    rw [←Ruler.add,z]
    exact fires _ _
  obtain ⟨_,q,w⟩ := determinate h a
  refine ⟨b,?_,by omega⟩
  rw [q,tap_inj w,z]

def walk (t level : Nat → Nat) := ∀ n,
  move (frame seed (t n)) (tap (level n)) (t (n+1)-t n) (tap (level (n+1)))

theorem simplify {t level : Nat → Nat} (h : walk t level) (m : Nat)
    (p : t 0=period (level 0)*(2*m+1)) (n : Nat) :
    ∃ b,t n=period (level n)*(2*b+1) ∧ (b=0 ∨ b+n≤m) := by
  induction n with
  | zero => exact ⟨m,p,Or.inr (by omega)⟩
  | succ n ih =>
    obtain ⟨a,g,v⟩ := ih
    have f := h n
    have u := f.2.1.1
    rw [g] at f u
    obtain ⟨b,d,w⟩ := halve (m:=a) f
    exact ⟨b,by omega,by omega⟩

theorem stabilizes {t level : Nat → Nat} (h : walk t level) :
    ∃ m,∀ n≥m,t n=period (level n) ∧ level (n+1)=level n+1 := by
  obtain ⟨j,m,a,p⟩ := (active_iff _ _).mp (h 0).1
  rw [←tap_inj a] at p
  refine ⟨m,?_⟩
  intro n l
  obtain ⟨b,e,d⟩ := simplify h m p n
  rw [show b=0 by omega,show (2*0+1:Nat)=1 by rfl,Nat.mul_one] at e
  have g := h n
  rw [e] at g
  exact ⟨e,tap_inj (determinate g (adjacent (level n))).2.2⟩

end Rule30.Grid.DelayWord.Five
