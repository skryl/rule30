import Rule30.TrackStackLast

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

variable {L : Line} {c F n B s t a : Nat}

theorem Last.due (g : Stride L c F) (x : Last c B L n t) :
    c≤t ∧ F∣t-c ∧ t+F=c+F*(8^n*B) := by
  have l : 0<B := by
    clear g
    induction x with
    | tip l _ => omega
    | pass _ _ ih => exact ih
  obtain ⟨_,y,p⟩ := last g l n
  rw [x.unique y];exact p

/-- A request sent east from the next stage really gets back
before the first input of the final group at this stage. -/
theorem returnTime (g : Stride L c F) (x : Last c B (divide L c) n t)
    (start k : Nat) :
    let back := atSite start (k+1) t+1
    back=atSite start k t+2 ∧
      First L (t+1) (t+F) ∧ back<atSite start k (t+F) ∧
      Count L t 7 (t+F*7) ∧ Count L t 8 (t+F*8) := by
  obtain ⟨p,y,_⟩ := x.due g.divided
  have z : F∣t-c := Nat.dvd_trans (Nat.dvd_mul_right _ _) y
  have := g.gap
  exact ⟨by unfold atSite;omega,g.again p z,by unfold atSite;omega,
    g.nth p z _,g.nth p z _⟩

theorem own (g : Stride L c F) (x : Last c B (divide L c) n t)
    (s : Nat) (q : Count L t 7 s) :
    s=t+F*7 ∧ First L (s+1) (t+F*8) := by
  obtain ⟨p,y,_⟩ := x.due g.divided
  have z : F∣t-c := Nat.dvd_trans (Nat.dvd_mul_right _ _) y
  rw [q.unique (g.nth p z 7),show t+F*8=t+F*7+F by omega]
  exact ⟨rfl,g.again (by omega) (by
    rw [show t+F*7-c=t-c+F*7 by omega]
    exact Nat.dvd_add z (Nat.dvd_mul_right _ _))⟩

end Rule30.TrackStack
