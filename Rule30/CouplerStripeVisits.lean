import Rule30.CouplerStripeBudget

/-! On a single ordinary orbit with an alternating east, the moving
Flare half-line can be present only finitely often at each fixed lag. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

open Rotor.Front.Pair.Compass.Queue.Flare

theorem carried (g : East x b) (t : Nat) : East (ray x t) b := by
  obtain ⟨z,f,h⟩ := g
  have e : run z t=z := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih,f.stable]
  refine ⟨offset z t,?_,?_⟩
  · intro i
    rw [offset,offset,show i+1+↑t=i+↑t+1 by omega,f _]
  intro i l
  rw [rayTail h t i l,ray,e]

theorem visits (g : East x b) {s : Nat → Nat} (o : ∀j<n,s j<s (j+1))
    (w : ∀j≤n,West (ray x (s j)) a) : n<capacity a b := by
  let f := fun k => ray x (s (n-k))
  refine budget (f:=f) (a:=a) (carried g _) (fun j _ => w _ (by omega)) ?_
  intro j l
  have d := o (n-(j+1)) (by omega)
  rw [show n-(j+1)+1=n-j by omega] at d
  let t := s (n-j)-s (n-(j+1))
  refine ⟨t,by unfold t;omega,↑t,by omega,?_⟩
  change ray (ray x (s (n-(j+1)))) t=ray x (s (n-j))
  rw [←rayAdd,show s (n-(j+1))+t=s (n-j) by unfold t;omega]

theorem fallsBehind (g : East x b) (a : Int) :
    ∃n : Nat,∀t≥n,¬West (ray x t) a := by
  apply Classical.byContradiction
  intro h
  have r (n : Nat) : ∃t,n≤t ∧ West (ray x t) a := by
    apply Classical.byContradiction
    intro q
    exact h ⟨n,fun t l e => q ⟨t,l,e⟩⟩
  let s : Nat → Nat := Nat.rec (Classical.choose (r 0)) (fun _ t => Classical.choose (r (t+1)))
  have w (j : Nat) : West (ray x (s j)) a := by
    cases j with
    | zero => exact (Classical.choose_spec (r 0)).2
    | succ j => exact (Classical.choose_spec (r (s j+1))).2
  exact Nat.lt_irrefl _ (visits (a:=a) (s:=s) g (n:=capacity a b)
    (fun j _ => (Classical.choose_spec (r (s j+1))).1) (fun j _ => w j))

theorem lag (g : East x b) (a : Int) :
    ∃n : Nat,∀t≥n,∀i≥a+↑t,∀p,¬Base (run x t) i p := by
  obtain ⟨n,h⟩ := fallsBehind g a
  refine ⟨n,?_⟩
  intro t d i l p e
  apply h _ d
  refine ⟨p+(a+↑t-i),?_⟩
  intro j z
  rw [ray,offset,e _ (by omega)]
  congr 1;omega

end Rule30.Coupler.Stripe
