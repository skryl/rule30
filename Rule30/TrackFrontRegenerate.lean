import Rule30.TrackFrontDescent

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

open QueueVeto.FuseLine (live)

variable {x : Row} {q a b : Int}

theorem progress (h : Spot x q a) (g : Spot (step x) (q+39) b)
    (u : 16≤mark x q a) (v : 0<clock x a (q+a)) :
    clock (step x) b (q+39+b)<clock x a (q+a) ∧
    mark (step x) (q+39) b=mark x q a+1+2*(b-a) := by
  unfold Spot at h g
  rw [show q+39+b=q+a+39+(b-a) by omega] at g
  unfold mark at *
  have l := h.lower g
  have s := down h g (by omega) v
  rw [show q+39+b=q+a+39+(b-a) by omega]
  exact ⟨s.1,by omega⟩

theorem normal (h : Spot x q a) (u : 16≤mark x q a) (n : Nat)
    (m : clock x a (q+a)≤n) :
    ∃t : Nat,t≤n ∧ ∃b,live (run x t) b ∧ (q+39*↑t+b)%143=66 ∧
      ↑t+2*b=2*a+30-mark x q a := by
  induction n using Nat.strongRecOn generalizing x q a with
  | ind n ih =>
    have e : 16≤rate x a (q+a) := by unfold mark at u;omega
    by_cases k : clock x a (q+a)=0
    · obtain ⟨f,c⟩ := (inspect h e).2.2.1 k
      refine ⟨0,by omega,a,⟨h.1.phase (by omega),?_⟩,by omega,by unfold mark;omega⟩
      rw [run,Bool.eq_not_of_ne h.2,same (j:=66) (by omega)]
      decide
    obtain ⟨b,g⟩ := h.next
    obtain ⟨l,d⟩ := progress h g u (by omega)
    have w := ((once h g).2 u).1
    obtain ⟨t,j,c,f,p,r⟩ := ih (n-1) (by omega) g w (by omega)
    refine ⟨1+t,by omega,c,?_,by omega,by omega⟩
    rw [run_add]
    exact f

theorem regenerate (h : Spot x q a) (u : 16≤mark x q a) :
    ∃t : Nat,t≤39 ∧ ∃b,a-14≤b ∧ live (run x t) b ∧ (q+39*↑t+b)%143=66 ∧
      ↑t+2*b=2*a+30-mark x q a := by
  have e : 16≤rate x a (q+a) := by unfold mark at u;omega
  have c := inspect h e
  obtain ⟨t,l,b,v,f,d⟩ := normal h u _ (Nat.le_refl _)
  exact ⟨t,by omega,b,by unfold mark at d;omega,v,f,d⟩

end Rule30.TrackFront
