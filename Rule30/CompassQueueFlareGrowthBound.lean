import Rule30.CompassQueueFlareGrowthFuel

/-! An explicit bound on the first source mark, using input length
alone. A finite search below the bound suffices on positive tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
open Pulse (Word)
open CTS (Config next)

def allowance (n : Nat) := 6+48*(n*n)
def bound (n : Nat) := n+allowance n

theorem fuelTotal (k n : Nat) : fuel k n+6*n=6+6*n*2^k := by
  induction k generalizing n with
  | zero => simp [fuel]
  | succ k ih =>
    have g := ih (2*n)
    rw [fuel,Nat.pow_succ',←Nat.mul_assoc (6*n),show 6*n*2=6*(2*n) by omega]
    omega

theorem quadratic (n : Nat) : fuel (passes n) n≤allowance n := by
  by_cases e : n=0
  · subst n
    have a := fuelTotal (passes 0) 0
    simp [allowance] at a ⊢
    omega
  have a := Nat.log2_self_le (show 2*n≠0 by omega)
  have g : 2^(passes n)≤8*n := by
    rw [passes,Nat.pow_add]
    omega
  have d := Nat.mul_le_mul_left (6*n) g
  rw [Nat.mul_left_comm (6*n) 8 n, Nat.mul_assoc 6 n n] at d
  have h := fuelTotal (passes n) n
  unfold allowance
  omega

theorem shorterWord (j : Nat) (w : Word) : (packets j w).length≤w.length := by
  induction w generalizing j with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    have e := ih (j+1)
    have a : (picked j b).length≤1 := by
      unfold picked
      repeat' first | split | decide
    rw [packets,List.length_cons,List.length_append]
    omega

theorem forever (w : Word) (h : Safe (begin w) (bound w.length)) : Quiet (begin w) := by
  obtain ⟨a,b⟩ := through 0 w [] (allowance w.length) (by rw [List.append_nil];exact h)
  change Quiet (row 0 w)
  rw [generation]
  rw [List.nil_append,Nat.zero_add] at b
  rw [Nat.zero_add]
  refine ⟨a,?_⟩
  have e := shorterWord 0 w
  have d := quadratic w.length
  have g : 6+6*(packets 0 w).length≤allowance w.length := by
    have u := six ((2*w.length).log2+1) (2*w.length)
    rw [passes,fuel] at d
    omega
  rcases show w.length%4=0 ∨ w.length%4=1 ∨ w.length%4=2 ∨ w.length%4=3 by omega with l|l|l|l
  · rw [modRow (i:=w.length) (j:=even false) _ l] at b ⊢
    exact evenEnough _ _ _ e (b.limit d)
  · rw [modRow (i:=w.length) (j:=odd false) _ l] at b ⊢
    exact oddEnough _ _ (b.limit g)
  · rw [modRow (i:=w.length) (j:=even true) _ l] at b ⊢
    exact evenEnough _ _ _ e (b.limit d)
  rw [modRow (i:=w.length) (j:=odd true) _ l] at b ⊢
  exact oddEnough _ _ (b.limit g)

theorem minimal (f : Nat → Prop) [DecidablePred f] (n : Nat) (g : ∃ i<n,f i) :
    ∃ i<n,f i ∧ ∀ j<i,¬f j := by
  induction n with
  | zero => simp at g
  | succ n ih =>
    by_cases h : ∃ i<n,f i
    · obtain ⟨i,e,v,w⟩ := ih h
      exact ⟨i,by omega,v,w⟩
    obtain ⟨i,e,v⟩ := g
    exact ⟨i,e,v,fun j a y => h ⟨j,by omega,y⟩⟩

theorem firstBy (w : Word) (h : Halts next target.marked (begin w)) :
    ∃ i<bound w.length,target.marked (atStep w i) ∧ ∀ j<i,¬target.marked (atStep w j) := by
  let f := fun i => target.marked (atStep w i)
  letI : DecidablePred f := by intro i;unfold f Plan.Target.marked;infer_instance
  apply minimal f
  by_cases e : ∃ i<bound w.length,f i
  · exact e
  exact False.elim (forever w (fun i l g => e ⟨i,l,g⟩) h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
