import Rule30.MovingReelFiniteCone

/-! The exact number of accepted reports on both the spatial and temporal detectors. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

variable (d : Dock) (k : Nat) (v : Bool)
def event (t : Nat) := ∃ j,2*j+1≤k ∧ t=lead (d.time+24) d.m+14969+26734*j

theorem signal (l : 102≤d.m) (t : Nat) :
    (Short.token.fires (run (seed d k v) t) ↔ v=false ∧ event d k t) ∧
      (Short.hit (seed d k v) t ↔ v=false ∧ event d k t) := by
  by_cases g : t≤launch d k+700
  · have p := Short.remoteResult d l v t
    dsimp only at p
    rw [d.contact] at p
    obtain ⟨a,b⟩ := before d k v _ g
    have e : (∃ j,t=lead (d.time+24) d.m+14969+26734*j) ↔ event d k t := by
      constructor
      · rintro ⟨j,w⟩
        exact ⟨j,by unfold launch speed at g;omega,w⟩
      rintro ⟨j,_,w⟩
      exact ⟨j,w⟩
    rw [a,b,p.1,p.2,e]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have a := after d k v t (by omega)
  have b : ¬event d k t := by
    rintro ⟨j,q,w⟩
    unfold launch speed at g;omega
  exact ⟨⟨fun w => (a (Short.sound w)).elim,fun u => (b u.2).elim⟩,
    ⟨fun w => (a w).elim,fun u => (b u.2).elim⟩⟩

theorem packet (j : Nat) (l : j≤k) :
    let y := run (seed d k v) (lead (d.time+24) d.m+speed*j+13)
    y 2=(!(!v && decide (j%2=1))) ∧ Packet.Has y 3 4 (if v then 6 else 3) := by
  have g := (d.passage v).packet d.even j
  dsimp only at g ⊢
  have e := cone d k v _ (l:=show lead (d.time+24) d.m+speed*j+13≤launch d k+800 by
    unfold launch speed;omega)
  constructor
  · rw [e _ (by omega)];exact g.1
  intro i u
  rw [e _ (by omega)];exact g.2 i u

end Finite
end Retry
end Rule30.MovingReel
