import Rule30.TrackCableOrder

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)
open TrackPointer (Meet Visit Repeat trips)

def raw (u : Word) (t i : Nat) :=
  run (source u) (t+i/2) (east u t (i/2)-↑(i%2))

def Sent (u : Word) (t T : Nat) (m : Message) :=
  ∃d,First (fun i => raw u t i=false) 0 d ∧
    T=t+d/2+(east u t (d/2)).toNat ∧
    (m.high=true ↔ phase (place u) t d=0) ∧
    (m.fresh=true ↔ ¬Known (place u) t d)

theorem receipt (u : Word) (t T : Nat) (m : Message) :
    Sent u t T m ↔ T=date u t ∧ m=code u t := by
  have f : raw u t=bit (place u) t := funext fun i => (sample u t i).symm
  have z := TrackStation.terminal u t
  have g := (distance u t).2
  have y := sent z
  rw [Sent,f]
  constructor
  · rintro ⟨d,e,x,w,r⟩
    have := First.unique e z;subst d
    have a := Bool.eq_iff_iff.mpr (w.trans y.1.symm)
    have b := Bool.eq_iff_iff.mpr (r.trans y.2.symm)
    refine ⟨x.trans g,?_⟩
    exact (show ∀u v : Message,u.high=v.high → u.fresh=v.fresh → u=v by
      intro u v;cases u;cases v;simp;exact And.intro) _ _ a b
  rintro ⟨rfl,rfl⟩
  exact ⟨_,z,g.symm,y⟩

/-- Apply the receiver to any wire that delivers these local packets. -/
theorem feed {u : Word} (h : u≠[]) (P : CTS.Program) {p : Wire}
    (l : ∀t,Sent u t (date u t) (p t)) :
    (∃n,Output (tip0 u) p P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  rw [show p=code u from funext fun t => ((receipt ..).mp (l t)).2]
  exact detector h _

end Rule30.TrackCable
