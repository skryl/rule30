import Rule30.TrackQuorumPursuitPeriodic

/-! Two neighboring sites suffice for an obstruction to all-high
traces. The choice of site supplies a backward recurrence for the
unobserved neighbor. No periodicity of that choice is needed for
this recovery step. -/
namespace Rule30.TrackQuorum.Pursuit
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def Pair (s : Nat → Int) (i : Int) (c : Nat) :=
  ∀t,c≤t → s t=i ∨ s t=i+1

def Bright (x : Row) (s : Nat → Int) (c : Nat) :=
  ∀t,c≤t → run x t (s t)=true

variable {x y : Row} {s : Nat → Int} {a b i : Int} {c t : Nat}

theorem covered (p : Pair s i c) (h : Bright x s c) (l : c≤t)
    (v : run x t (i+1)=false) : run x t i=true := by
  have u := h _ l
  rcases p _ l with r|r
  · rwa [r] at u
  rw [r,v] at u;contradiction

theorem lock (e : Center.Edge x a) (p : Pair s i c) (h : Bright x s c)
    (l : c≤t) (v : run x t (i+1)=false) : run x t (i+1+1)=false := by
  apply Bool.eq_false_iff.mpr
  intro u
  have persist (m : Nat) : run x (t+m) (i+1)=false ∧ run x (t+m) (i+1+1)=true := by
    induction m with
    | zero => exact ⟨v,u⟩
    | succ m ih =>
      rw [←Nat.add_assoc]
      have w := covered p h (by omega) ih.1
      constructor
      · rw [run,step,localRule,Int.add_sub_cancel,w,ih.1,ih.2]
        rfl
      rw [run,step,localRule,Int.add_sub_cancel,ih.1,ih.2]
      rfl
  obtain ⟨u,k,g⟩ := Center.later_high e (i+1) t
  have b := (persist (u-t)).1
  rw [Nat.add_sub_of_le k,g] at b
  contradiction

theorem recurrence (e : Center.Edge x a) (p : Pair s i c) (h : Bright x s c)
    (l : c≤t) (k : s t=i) :
    run x t (i+1)=(!run x (t+1) (i+1)) := by
  have w : run x t i=true := k ▸ h t l
  rw [run,step,localRule,Int.add_sub_cancel,w]
  cases r : run x t (i+1)
  · rw [lock e p h l r];rfl
  rfl

theorem readLeft (p : Pair s i c) (h : Bright x s c) (l : c≤t) :
    run x t i=(!(run x t (i+1) && run x (t+1) (i+1))) := by
  cases v : run x t (i+1)
  · exact covered p h l v
  rw [run,step,localRule,Int.add_sub_cancel,v]
  cases run x t i <;> rfl

theorem together (e : Center.Edge x a) (d : Center.Edge y b)
    (p : Pair s i c) (h : Bright x s c) (g : Bright y s c) (l : c≤t) :
    run x t (i+1)=run y t (i+1) := by
  obtain ⟨u,k,_,r⟩ := falls e i t
  have w := h (u+1) (by omega)
  have m : s (u+1)=i+1 := by
    rcases p (u+1) (by omega) with z|z
    · rw [z,r] at w;contradiction
    exact z
  have earlier (n v : Nat) (lv : c≤v) (nv : v+n=u+1) :
      run x v (i+1)=run y v (i+1) := by
    induction n generalizing v with
    | zero =>
      rw [show v=u+1 by omega,←m,h _ (by omega),g _ (by omega)]
    | succ n ih =>
      rcases p v lv with z|z
      · rw [recurrence e p h lv z,recurrence d p g lv z,ih (v+1) (by omega) (by omega)]
      rw [←z,h _ lv,g _ lv]
  exact earlier (u+1-t) t l (by omega)

theorem adjacent (e : Center.Edge x a) (d : Center.Edge y b)
    (p : Pair s i c) (h : Bright x s c) (g : Bright y s c) (l : c≤t) :
    run x t (i+1)=run y t (i+1) ∧ run x t i=run y t i := by
  have z := together e d p h g l
  exact ⟨z,by rw [readLeft p h l,readLeft p g l,z,together e d p h g (show c≤t+1 by omega)]⟩

end Rule30.TrackQuorum.Pursuit
