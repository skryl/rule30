import Rule30.QueueDialPorticoVeto

/-! The unique moving launch trajectory and the first guard match on the actual, unmodified row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


def route (q : Clock) (size len m r initial : Nat) : Nat → Nat → Prop
  | 0,u => u=initial
  | j+1,u => ∃v t,route q size len m r initial j v ∧ moves q size len m r (q.row v) t ∧ u=v+t

variable (p : CTS.Program) (w : Word) (n : Nat)

theorem routed (live : ∀i,flow p w i≠[]) (u : Nat) :
    route (meter p w) p.size (data p).length w.length (width p) (start p w 0) n u ↔ u=start p w n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,v,g⟩ : ∃b v,flow p w n=b::v := by
      cases e : flow p w n with
      | nil => exact False.elim (live n e)
      | cons b v => exact ⟨b,v,rfl⟩
    rw [route]
    constructor
    · rintro ⟨a,d,h,x,rfl⟩
      rw [(ih _).mp h] at x ⊢
      exact (motion p w n b v g d).mp x
    intro ueq
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right ..) (margin p w n b v g))
    exact ⟨_,d,(ih _).mpr rfl,(motion p w n b v g d).mpr e.symm,ueq.trans e⟩

theorem liveInside (live : flow p w n≠[]) :
    let t := delay p w n
    0<t ∧ instant p w n+t<instant p w (n+1) ∧
    matchWord p w n (frame (bed p w) (instant p w n+t))=true ∧
    (∀s<t,matchWord p w n (frame (bed p w) (instant p w n+s))=false) ∧
    (hot p w n (frame (bed p w) (instant p w n+t))=true ↔
      (flow p w n).head?=some true) := by
  intro t
  have g (u : Nat) : frame (bed p w) (instant p w n+u)=rest p w n u := by
    rw [Ruler.add,←physical];rfl
  have z := interior p w n live
  have f := earliest p w n
  simp only [g]
  refine ⟨z.1,z.2,f.1,f.2,?_⟩
  rw [←result p w n live]
  constructor
  · exact fun a => ⟨_,f,a⟩
  rintro ⟨u,l,y⟩
  rw [(exactTime p w n u).mp l] at y
  exact y

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
