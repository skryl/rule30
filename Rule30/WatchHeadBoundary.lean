import Rule30.Locality
import Rule30.Cascade

/-!
A pulse from the extreme right of a light cone can toggle its target
only along one path. At a blank next cell, transmission implies a blank
right suffix of the reference row. A simultaneous return turns this
local fact into a zero test on an arbitrarily long field.
-/
namespace Rule30.HeadBoundary

variable {x y : Row} {j : Int} {t : Nat}

/-- A single empty channel between two bits gives XOR, regardless of
the rest of the row. The two endpoints are separated by twice the time. -/
theorem clear (h : 0<t)
    (blank : ∀ i, j<i → i<j+2*↑t → x i=false) :
    run x t (j+↑t)=(x j ^^ x (j+2*↑t)) := by
  induction t generalizing x j with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t
      rw [run,run,step,show j+↑(0+1:Nat)-1=j by omega,
        blank (j+↑(0+1:Nat)) (by omega) (by omega),
        show j+↑(0+1:Nat)+1=j+2*↑(0+1:Nat) by omega]
      simp [localRule]
    have b : ∀ i, j+1<i → i<j+1+2*↑t → step x i=false := by
      intro i a c
      rw [step,blank _ (by omega) (by omega),blank _ (by omega) (by omega),
        blank _ (by omega) (by omega)]
      rfl
    have u : step x (j+1)=x j := by
      rw [step,Int.add_sub_cancel,blank (j+1) (by omega) (by omega),
        blank (j+1+1) (by omega) (by omega)]
      simp [localRule]
    have v : step x (j+1+2*↑t)=x (j+2*↑(t+1:Nat)) := by
      rw [step,blank _ (by omega) (by omega),blank _ (by omega) (by omega),
        show j+1+2*↑t+1=j+2*↑(t+1:Nat) by omega]
      simp [localRule]
    rw [show j+↑(t+1:Nat)=j+1+↑t by omega,Nat.add_comm t,run_add,run,run,
      ih (by omega) b,u,v,Nat.add_comm 1]

/-- The second row may be arbitrary on either side of the half-open
cone. A difference at its tip forces a clear path through the first row.
If the next site is zero there as well, all later sites must be zero. -/
theorem exposed
    (same : ∀ i, j≤i → i<j+2*↑t → x i=y i)
    (blank : ∀ i, j+2*↑t≤i → x i=false)
    (diff : run x t (j+↑t) ≠ run y t (j+↑t))
    (low : run x t (j+↑t+1)=false) :
    ∀ i, j+↑t<i → run x t i=false := by
  induction t generalizing j with
  | zero =>
    intro i hi
    exact blank _ (by omega)
  | succ t ih =>
    let k := j+↑(t+1:Nat)
    have a : run x t (k-1)=run y t (k-1) :=
      light_cone (fun i u v => same i (by unfold k at *;omega) (by unfold k at *;omega))
    have b : run x t k=run y t k :=
      light_cone (fun i u v => same i (by unfold k at *;omega) (by unfold k at *;omega))
    change localRule (run x t (k-1)) (run x t k) (run x t (k+1)) ≠
      localRule (run y t (k-1)) (run y t k) (run y t (k+1)) at diff
    rw [←a,←b] at diff
    have c : run x t k=false := by
      cases g : run x t k
      · rfl
      simp [localRule,g] at diff
    have e : run x t (k+1)≠run y t (k+1) := fun f => diff (by rw [f])
    change step (run x t) (k+1)=false at low
    rw [step,Int.add_sub_cancel,c,localRule] at low
    simp at low
    have d := low.1
    have v := low.2
    rw [show k+1=j+2+↑t by unfold k;omega] at e v
    have g := ih (j:=j+2)
      (fun i u w => same i (by omega) (by omega)) (fun i u => blank i (by omega)) e v
    have f (i : Int) (hi : k≤i) : run x t i=false := by
      by_cases p : i=k
      · rw [p,c]
      by_cases q : i=k+1
      · rw [q,d]
      exact g i (by unfold k at *;omega)
    intro i hi
    change k<i at hi
    rw [run,step,f _ (by omega),f _ (by omega),f _ (by omega)]
    rfl

/-- When the reference right suffix returns, the right corner bit
can change the target exactly when the intervening word is zero. -/
theorem toggle (pos : 0<t)
    (same : ∀ i, j≤i → i<j+2*↑t → x i=y i)
    (blank : ∀ i, j+2*↑t≤i → x i=false)
    (back : ∀ i, j≤i → run x t (i+↑t)=x i)
    (guard : x (j+1)=false) :
    run y t (j+↑t) ≠ x j ↔
      y (j+2*↑t)=true ∧ ∀ i, j<i → x i=false := by
  constructor
  · intro h
    have d : run x t (j+↑t)≠run y t (j+↑t) := by rw [back _ (by omega)];exact Ne.symm h
    have z : run x t (j+↑t+1)=false := by
      rw [show j+↑t+1=j+1+↑t by omega,back _ (by omega),guard]
    have e := exposed same blank d z
    have f (i : Int) (hi : j<i) : x i=false :=
      (back i (by omega)).symm.trans (e _ (by omega))
    refine ⟨?_,f⟩
    cases g : y (j+2*↑t)
    · apply False.elim
      apply d
      apply light_cone
      intro i u v
      by_cases c : i=j+2*↑t
      · rw [c,g,blank _ (by omega)]
      exact same _ (by omega) (by omega)
    rfl
  rintro ⟨u,v⟩
  have b : ∀ i, j<i → i<j+2*↑t → y i=false :=
    fun i h l => (same i (by omega) l).symm.trans (v i h)
  rw [clear pos b,←same _ (by omega) (by omega),u]
  cases x j <;> decide

/-- The leading three rays all return within two ticks. -/
theorem first_three (r : Int) (h : ∀ i, r≤i → x i=false) (i : Int) (hi : r-3≤i) :
    run x 2 (i+2)=x i := by
  have c (k : Int) : step x (k+1)=localRule (x k) (x (k+1)) (x (k+1+1)) := by
    rw [step,Int.add_sub_cancel]
  change localRule (step x (i+2-1)) (step x (i+2)) (step x (i+2+1))=_
  rw [show i+2-1=i+1 by omega,show i+2=i+1+1 by omega,c,c,c,
    h (i+1+1+1) (by omega),h (i+1+1+1+1) (by omega)]
  cases x i <;> cases x (i+1) <;> cases x (i+1+1) <;> rfl

def power (n : Nat) := 2*2^(n-3)

theorem capacity (n : Nat) : n<2*power n := by
  have h : n-3<2^(n-3) := Nat.lt_two_pow_self
  unfold power
  omega

/-- The support bound is in ordinary sites. A return restores every
site on or to the right of the chosen translated origin. -/
theorem returns (n : Nat) (h : ∀ i, j+↑n≤i → x i=false) (s : Nat)
    (i : Int) (hi : j≤i) :
    run x (s+power n) (i+↑(s+power n:Nat))=run x s (i+↑s) := by
  let r := j+↑n-4
  have b : ∀ k, k<0 → Cascade.frame x r (0+2) k=Cascade.frame x r 0 k := by
    intro k hk
    rw [Cascade.frame,Cascade.frame,run,Int.natCast_zero,Int.add_zero,
      show r+↑(0+2:Nat)-k=r-k+2 by omega]
    exact first_three _ h _ (by unfold r;omega)
  have e := Cascade.repeat_from_tail x r 0 2 b (n-3) s (r-i) (by unfold r;omega)
  rw [Nat.zero_add,Cascade.frame,Cascade.frame,
      show r+↑(s+2*2^(n-3):Nat)-(r-i)=i+↑(s+2*2^(n-3):Nat) by omega,
      show r+↑s-(r-i)=i+↑s by omega] at e
  exact e

end Rule30.HeadBoundary
