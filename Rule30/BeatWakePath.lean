import Rule30.BeatWakeEast
import Rule30.BeatReachResult

namespace Rule30.Coupler.Beat.Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j p q : Int} {n t : Nat}

/-! Every silent, nonconstant, periodic-east row gives a path
trapped between speeds 2/3 and 1. No claim about an unverified
finite graph is needed for this implication. -/

def Sleep (x : Row) (a : Int) := ∀s,¬Pair x (a-1) s

theorem first (f : ∀i≤b,x i=bit (q+i)) (e : x j≠bit (q+j)) :
    ∃i,i≤j ∧ Spot x q i := by
  suffices r : ∀n : Nat,∀k : Int,k≤b+↑n → x k≠bit (q+k) → ∃i,i≤k ∧ Spot x q i from
    r (j-b).toNat j (by omega) e
  intro m
  induction m with
  | zero => exact fun k l d=>False.elim (d (f k (by omega)))
  | succ m ih =>
    intro k l d
    by_cases h : ∀i<k,x i=bit (q+i)
    · exact ⟨k,by omega,h,d⟩
    apply Classical.byContradiction
    intro z
    apply h
    intro i w
    apply Classical.byContradiction
    intro u
    obtain ⟨a,v,p⟩ := ih i (by omega) u
    exact z ⟨a,by omega,p⟩

theorem lower (h : Ready x a) (g : Sleep x a)
    (u : Spot (run x t) (-a+10*↑t) i) : 2*↑t+(3*a-22)≤3*i := by
  have e : a+10*↑(t/15:Nat)+1<i := by
    by_cases r : i≤a+10*↑(t/15:Nat)+1
    · apply False.elim
      apply u.2
      rw [(Reach.quiet h).mp g (t/15) t (by omega) i r,clock]
      exact same (by omega)
    omega
  omega

theorem corridor (h : Ready x a) (g : Sleep x a) (c : East x) (w : x≠clock a 0) :
    ∃d : Nat → Int,Path x (-a) d ∧ ∃u : Int,∀t : Nat,
      2*↑t+(3*a-22)≤3*d t ∧ d t≤↑t+u := by
  obtain ⟨u,r⟩ := upper h c w
  have f (t : Nat) : ∃i,Spot (run x t) (-a+10*↑t) i ∧ i≤↑t+u := by
    obtain ⟨j,l,e⟩ := r t
    have b : ∀i≤a+1,run x t i=bit (-a+10*↑t+i) := by
      intro i v
      rw [(Reach.quiet h).mp g 0 t (by omega) i (by omega),clock]
      exact same (by omega)
    rw [clock,show j-a+10*↑t= -a+10*↑t+j by omega] at e
    obtain ⟨i,v,d⟩ := first b e
    exact ⟨i,d,by omega⟩
  let d := fun t=>Classical.choose (f t)
  have r (t : Nat) : Spot (run x t) (-a+10*↑t) (d t) ∧ d t≤↑t+u :=
    Classical.choose_spec (f t)
  exact ⟨d,fun t=>(r t).1,u,fun t=>⟨lower h g (r t).1,(r t).2⟩⟩

theorem reduction (gap : Gap) (h : Ready x a) (c : East x) :
    Sleep x a ↔ x=clock a 0 := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro z
    obtain ⟨d,p,u,e⟩ := corridor h g c z
    exact gap _ _ _ p (3*a-22) u (fun t=>(e t).1) (fun t=>(e t).2)
  intro e t
  rw [e];exact silent a t

end Rule30.Coupler.Beat.Wake
