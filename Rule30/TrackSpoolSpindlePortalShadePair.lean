import Rule30.TrackSpoolSpindlePortalShadeInput

/-!
For each positive k, two rows differing only in one input site
produce counts 2k and 2k+1. The quotient operation happens at the
same absolute sites and ticks in both runs. There is no dependence
of the observer date on the selector.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
open Grid.Revisit.ClockRail.Machine

def program (k : Nat) := Contact.program (2*k)
def date (k : Nat) := 1834+1020*k
def address (k : Nat) := 2562+1426*k
def read (k : Nat) (a b c : Bool) (t j : Nat) :=
  Rule30.run (seed (program k) a b c) (date k+t) (↑(date k+t:Nat)-↑(address k+j:Nat))

theorem timing {k : Nat} (l : 0<k) (a : Bool) :
    Restart.Valid (program k) (0,a) ∧ Board.count (program k) a=2*k+a.toNat ∧
    readyAt (program k) a=date k ∧ Board.cut (program k)=address k := by
  obtain ⟨u,r⟩ := Contact.timed (show 0<2*k by omega) a
  obtain ⟨p,q⟩ := Contact.length (show 0<2*k by omega)
  refine ⟨u,r,?_,?_⟩
  · unfold readyAt program date base
    rw [q,r,show (2*k+a.toNat)/2=k by cases a <;> simp <;> omega]
    omega
  unfold address program;omega

theorem runPair {k : Nat} (l : 0<k) (a b c : Bool) :
    let y := read k a b c
    y 0 89=b ∧ y 0 90=(c ^^ odd k) ∧ y 1 87=a ∧ y 1 88=false ∧
    y 3 89=(b ^^ a) ∧ y 3 90=(!(c ^^ odd k ^^ (a && b))) := by
  obtain ⟨u,r,p,q⟩ := timing l a
  have t := observed u b c
  have h : odd (2*k+a.toNat)=a := by cases a <;> simp [odd] <;> omega
  dsimp only [probe] at t
  rw [p,q,result,digit,r,h,show (2*k+a.toNat)/2=k by cases a <;> simp <;> omega] at t
  exact t

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
