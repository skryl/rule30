import Rule30.DoubleTapeBeaconEntry

/-! A prepared controller arrives on an exact profile with two
guards: the right guard of its output and a ten-bit temporal
signature seventeen sites to the west. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
open Two.Feedback
set_option Elab.async false

theorem Launch.advance {x : Row} {j : Int} {q : Bool}
    (h : Launch x j q) (k : Nat) :
    Launch (frame x (8*k)) (j-16*k) q := by
  obtain ⟨a,b⟩ := h.tail.shift k
  refine ⟨?_,b.trans h.2.1,?_⟩
  · intro i lt
    rw [←march j k i (by omega)]
    exact light_cone (fun _ _ _ => h.1 _ (by omega))
  rw [show j-16*k+1=j-16*k-16+17 by omega]
  exact a.head.2

theorem Prepared.incoming {x : Row} {a : Int} {r d : Nat} {q : Bool}
    (h : Prepared x a r q) (l : span r d) :
    Beacon.Incoming (shift (send x a r d) 1) (8*d) q := by
  unfold span at l
  constructor
  · have z := (Launch.advance (h.moved d) (d-r)).moved (1-↑(8*d:Nat))
    rw [←Ruler.add,show 8*r+8*(d-r)=8*d by omega,
      show output r d-16*↑(d-r:Nat)-(1-↑(8*d:Nat))=0 by unfold output;omega] at z
    have eq (y : Row) : run (shift y 1) (8*d)=shift (frame y (8*d)) (1-↑(8*d:Nat)) := by
      funext i
      rw [readFrame,move,shift,shift,show i-↑(8*d:Nat)+1=i+(1-↑(8*d:Nat)) by omega]
    rw [eq]
    exact z
  have f := h.first (d:=d+2) (by unfold span;omega)
  have e : send x a r (d+2)=shift (shift (send x a r d) 1) (-17) := by
    funext i
    simp only [send,origin,shift]
    apply congrArg x
    omega
  rw [e,show 8*(d+2)-9=8*d+7 by omega] at f
  simpa only [First,tag,readMoved] using f

namespace Beacon

def Signal (x : Row) (t : Nat) (P : Prop) :=
  Pulse.eventuallyRepeats x ∧ (∃ a : Int, ∀ i≥a, x i=false) ∧
  (∀ u, alarm.fires (run x u) ↔ t≤u ∧ period ∣ (u-t) ∧ P) ∧
  Ready (run x t) ∧ (run x t 0=true ↔ P)

variable {x : Row} {P : Prop} {t : Nat}

theorem Signal.eventually (h : Signal x t P) : alarm.eventually x ↔ P := by
  constructor
  · rintro ⟨u,a⟩
    exact ((h.2.2.1 u).mp a).2.2
  intro p
  exact ⟨t,(h.2.2.1 t).mpr ⟨Nat.le_refl _,by simp,p⟩⟩

theorem Signal.carry (h : Signal x t P) (n : Nat) :
    Ring.Gate (run x (t+period*n)) false ∧
    (run x (t+period*n+1211) (-936)=false ↔ P) ∧
    ∀ u, alarm.fires (run (flip (run x (t+period*n+1211)) (-936)) (period-1211+u)) ↔
      period ∣ u ∧ ¬P := by
  obtain ⟨a,q⟩ := h.2.2.2
  obtain ⟨g,b⟩ := a.cycle n
  have e := g.next.1.value.2.1
  rw [Ring.zbit,b,Bool.xor_false,show -Ring.center false= -936 by decide] at e
  rw [run_add _ (t+period*n),run_add _ t]
  refine ⟨g.next.1,?_,?_⟩
  · rw [e,←q]
    simp
  intro u
  rw [←q]
  have z := a.persistent n u
  simpa only [cut,Bool.not_eq_true] using z

end Beacon

namespace Code
open Beacon
variable (c : Code) (s : Five.State)

def beacon := mount (shift (c.row s) 1) (8*c.delay)

theorem incoming : Beacon.Incoming (shift (c.row s) 1) (8*c.delay) (c.result s) :=
  (c.prepared s).incoming c.enough

theorem signal {P : Prop} (a : accepted (c.row s) ↔ P) :
    Signal (c.beacon s) (8*c.delay) P := by
  have f := c.incoming s
  have q := (c.answer s).1.accepts.symm.trans a
  refine ⟨f.repeats,⟨max 0 c.lastSite,?_⟩,?_,f.arrive.1,?_⟩
  · intro i lo
    have z : beacon c s i=shift (c.row s) 1 i := Five.FromRay.high _ _ _ _ _ (by omega)
    exact z.trans ((c.patch s).2 _ (by omega))
  · intro u
    rw [beacon,f.detect,q]
  rw [beacon,f.arrive.2,q]

end Code
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
