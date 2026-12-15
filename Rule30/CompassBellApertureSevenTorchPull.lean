import Rule30.CompassBellApertureSevenTorchInverse

namespace Rule30.Watched.Control.Seven.Edge.Torch

def pull : Nat → Int → Row → Row
  | 0,_,y => y
  | d+1,m,y => pull d (m-1) (before d m y)

variable {d n : Nat} {l m : Int} {y x : Row}

theorem Outside.back (h : Outside y n l m) :
    run (pull n m y) n=y ∧ ∀ d≤n,
      Outside (run (pull n m y) d) d (l-18*(↑n-↑d)) (m-(↑n-↑d)) := by
  induction n generalizing y l m with
  | zero =>
    refine ⟨rfl,?_⟩
    intro d u
    obtain rfl : d=0 := by omega
    simpa [pull] using h
  | succ n ih =>
    obtain ⟨v,w⟩ := h.inverse
    obtain ⟨q,g⟩ := ih w
    have e : run (pull (n+1) m y) (n+1)=y := by rw [pull,run,q,v]
    refine ⟨e,?_⟩
    intro d p
    by_cases a : d=n+1
    · subst d;rw [e];simpa using h
    rw [pull,show l-18*(↑(n+1:Nat)-↑d)=l-18-18*(↑n-↑d) by omega,
      show m-(↑(n+1:Nat)-↑d)=m-1-(↑n-↑d) by omega]
    exact g d (by omega)

def mix (d : Nat) (x y : Row) : Row := fun i => x i ^^ wall d i ^^ y i

theorem base {i : Int} (h : y i=wall d i) : mix d x y i=x i := by
  simp [mix,h,Bool.xor_assoc]

theorem patch {i : Int} (h : x i=wall d i) : mix d x y i=y i := by
  simp [mix,h]

theorem stepMix (u : ∀ i : Int, i≤m+2 → x i=wall d i) (v : Outside y d l m) :
    step (mix d x y)=mix (d+1) (step x) (step y) := by
  funext i
  by_cases w : i≤m+1
  · have e : step x i=wall (d+1) i := by
      rw [step,u _ (by omega),u _ (by omega),u _ (by omega),behind]
    rw [patch e,step,step,patch (u _ (by omega)),patch (u _ (by omega)),patch (u _ (by omega))]
  have e : step y i=wall (d+1) i := by
    rw [step,v.upper _ (by omega),v.upper _ (by omega),v.upper _ (by omega),behind]
  rw [base e,step,step,base (v.upper _ (by omega)),base (v.upper _ (by omega)),
    base (v.upper _ (by omega))]

def ambient (x : Row) (n : Nat) (m : Int) :=
  ∀ d<n,∀ j : Int,j≤m+2 → run x d j=wall d j

theorem superpose (u : ambient x n m) (v : Outside y n l m) (p : d≤n) :
    run (mix 0 x (pull n m y)) d=mix d (run x d) (run (pull n m y) d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih (by omega),run,run]
    exact stepMix (m:=m-(↑n-↑d)) (fun j a => u d (by omega) _ (by omega))
      (v.back.2 d (by omega))

theorem delivery (u : ambient x n m) (v : Outside y n l m) (p : n%7=0) :
    run (mix 0 x (pull n m y)) n=mix 0 (run x n) y := by
  rw [superpose u v (Nat.le_refl _),v.back.1]
  funext i
  rw [mix,mix,wall,wall,p]

theorem shared (u : ambient x n m) (v : Outside y n l m) (p : d≤n)
    (i : Int) (a : i≤l-18*↑n ∨ m<i) :
    run (mix 0 x (pull n m y)) d i=run x d i := by
  rw [superpose u v p]
  apply base
  rcases a with w|w
  · exact (v.back.2 d p).lower i (by omega)
  exact (v.back.2 d p).upper i (by omega)

end Rule30.Watched.Control.Seven.Edge.Torch
