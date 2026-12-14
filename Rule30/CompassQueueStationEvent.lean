import Rule30.CompassQueueStationBand

/-!
Queue commands retain their positive event witnesses on a board
whose cells below the deepest observed terminal tap have changed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

namespace Same
variable {q : Panel} {k j t : Nat} {x y : Row} {w : Word} {p : Program}

theorem extend (a : Same q k x (q.deck j w)) (h : limit j w+2≤k)
    (v : Word) : q.Extend x (signals v) (2^(limit j w)*body v) := by
  have b := (q.exactExtension j w v _).mpr rfl
  rw [Panel.Extend] at b ⊢
  split at b
  · next z => rw [if_pos z];exact b
  next z =>
    rw [if_neg z]
    obtain ⟨i,u,e,r,g,d,f,l⟩ := b
    rw [←(q.measured g).1] at h
    exact ⟨i,u,e,r,a.found h g,(a.later _).mark (by omega) d,
      a.restored ((a.later _).later _) (by omega) f,l⟩

theorem header (a : Same (panel p) k x y) (d : Nat) :
    Tally.stored d 1 x=Tally.stored d 1 y := by
  have u : (panel p).tap k< -2 := by
    have v := (panel p).geometry k
    have e : (panel p).source=(-2:Int) := rfl
    omega
  rw [Tally.stored,Tally.stored]
  apply congrArg List.ofFn
  funext i
  exact Ruler.same a _ _ (by omega)

theorem hardware (a : Same (panel p) k x (install p j w)) :
    board (data p).length x=panel p ∧
    read p.size (data p).length x j=signals (p.rules (Queue.phase p j)) := by
  have b := Queue.hardware p j w
  dsimp only at b
  rw [board,Chime.clocked,read,a.header]
  exact b

theorem finish (a : Same (panel p) k x (install p j [])) (h : j+2≤k) :
    Event p.size (data p).length x true (skip j false) := by
  rw [Event,a.hardware.1,if_pos rfl]
  exact ⟨_,a.pop h ((panel p).endMark _)⟩

theorem command {b : Bool} (a : Same (panel p) k x (install p j (b::w)))
    (h : limit (j+3) w+2≤k) :
    Event p.size (data p).length x false (cost p j b w) ∧
    Same (panel p) k ((panel p).after x (cost p j b w))
      (install p (j+3) (w++production p j b)) := by
  let q := panel p
  constructor
  · have d : (if b then read p.size (data p).length x j else 0)=signals (production p j b) := by
      rw [a.hardware.2]
      cases b <;> simp [production,signals,body]
    have z := a.later (skip j b)
    rw [install,q.advance] at z
    rw [Event,a.hardware.1,if_neg (by decide : ¬false=true)]
    refine ⟨j,b,skip j b,_,a.pop (by unfold limit at h;omega) (q.symbol ..),?_,rfl⟩
    rw [d]
    exact z.extend h _
  rw [←result]
  exact a.later _

end Same

/-- All command starts and stops in this relation use ordinary strobe counts. -/
inductive Travel (p : Program) : Row → Nat → Nat → Prop
  | start {x} : Travel p x 0 0
  | next {x m t u} : Event p.size (data p).length x false t →
      Travel p ((panel p).after x t) m u → Travel p x (m+1) (t+u)

end Rule30.Rotor.Front.Pair.Compass.Queue.Station
