import Rule30.TrackHeartbeatHorizon

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Quantitative constraint on a raw stationary receiver.
With a left edge there cannot be arbitrarily long quiet intervals
relative to the current age. No common seed across inputs is needed. -/

def stretch (i z : Int) (s : Nat) := 2*s+(i+2-z).toNat

variable {x : Row} {z i : Int} {s : Nat}

theorem plateau (d : Center.Edge x z) (l : z≤i+↑s) (a b : Bool)
    (f : ∀t,s≤t → t≤stretch i z s → run x t i=a ∧ run x t (i+1)=b) : False := by
  let n := (i-(z-↑(s+1))).toNat
  have e : run x s (i+1-1-↑n)=run x (s+1) (i+1-1-↑n) := by
    apply Center.recover
    intro t h
    unfold n at h
    obtain ⟨u,v⟩ := f (s+t) (by omega) (by unfold stretch;omega)
    obtain ⟨r,k⟩ := f (s+1+t) (by omega) (by unfold stretch;omega)
    rw [←run_add,←run_add,Int.add_sub_cancel,v,k,u,r]
    exact ⟨rfl,rfl⟩
  rw [show i+1-1-↑n=z-↑(s+1) by unfold n;omega,
    (d.after s).2 _ (by omega),(d.after (s+1)).1] at e
  contradiction

theorem bright (d : Center.Edge x z) (l : z≤i+↑s) :
    ∃t,s≤t ∧ t≤stretch i z (stretch i z s) ∧ run x t i=true := by
  apply Classical.byContradiction
  intro none
  have dark (t : Nat) (a : s≤t) (b : t≤stretch i z (stretch i z s)) :
      run x t i=false := by
    cases h : run x t i
    · rfl
    exact False.elim (none ⟨t,a,b,h⟩)
  by_cases w : ∃t,s≤t ∧ t≤stretch i z s ∧ run x t (i+1)=true
  · obtain ⟨u,h,k,e⟩ := w
    apply plateau (i:=i) (s:=u) d (by omega) false true
    intro t a b
    refine ⟨dark t (by omega) (by unfold stretch at *;omega),?_⟩
    induction t with
    | zero => rwa [show 0=u by omega]
    | succ t ih =>
      by_cases y : t+1=u
      · rwa [y]
      rw [run,step,localRule,Int.add_sub_cancel,dark t (by omega)
        (by unfold stretch at *;omega),ih (by omega) (by omega)]
      rfl
  apply plateau d l false false
  intro t a b
  refine ⟨dark t a (by unfold stretch at *;omega),?_⟩
  cases h : run x t (i+1)
  · rfl
  exact False.elim (w ⟨t,a,b,h⟩)

theorem dark (d : Center.Edge x z) (l : z<i+↑s) :
    ∃t,s≤t ∧ t≤stretch (i-1) z s+1 ∧ run x t i=false := by
  apply Classical.byContradiction
  intro none
  have high (t : Nat) (a : s≤t) (b : t≤stretch (i-1) z s+1) : run x t i=true := by
    cases h : run x t i
    · exact False.elim (none ⟨t,a,b,h⟩)
    rfl
  apply plateau (i:=i-1) (s:=s) d (by omega) false true
  intro t a b
  rw [Int.sub_add_cancel]
  refine ⟨?_,high t a (by omega)⟩
  have e := high (t+1) (by omega) (by omega)
  rw [run,step,localRule,high t a (by omega)] at e
  cases h : run x t (i-1)
  · rfl
  rw [h] at e
  contradiction

end Rule30.TrackHeartbeat
