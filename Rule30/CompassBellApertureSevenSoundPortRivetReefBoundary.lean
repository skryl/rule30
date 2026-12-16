import Rule30.CompassBellApertureSevenSoundPortRivetReefSource

/-! The periodic medium itself is a forever-quiet preparation.
Every finite eastern prefix with that same entire western half
extends to two finite senders differing in precisely one bit.
One stays quiet forever and the other loses a beat. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def sea : Row := fun i => ground 7 ((41-i)%533).toNat

theorem reduced (k : Nat) : column (k%533)=column k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases l : k<533
    · rw [Nat.mod_eq_of_lt l]
    obtain ⟨m,rfl⟩ : ∃m : Nat,k=m+533 := ⟨k-533,by omega⟩
    rw [periodic,Nat.add_mod_right,ih m (by omega)]

theorem stable (i : Int) : sea (i+533)=sea i := by
  rw [sea,sea,show (41-(i+533))%533=(41-i)%533 by omega]

theorem seaLower (t n : Nat) : Lower (run sea t) (41+533*↑n) (7+t) := by
  induction t generalizing n with
  | zero =>
    intro k
    change ground 7 (((41:Int)-(41+533*↑n-k))%533).toNat=ground 7 k
    rw [show (((41:Int)-(41+533*↑n-k))%533).toNat=k%533 by omega,ground,field,reduced]
    rfl
  | succ t ih =>
    apply (ih n).next
    have e := (ih (n+1)).far 12
    rwa [show ((41:Int)+533*↑(n+1:Nat))-41*↑(12+1:Nat)=41+533*↑n by omega] at e

theorem extension (n : Nat) (a : Bool) (i : Int) (l : i≤site (distance n)) :
    board n a i=sea i := by
  have h := Fork.westward (seaLower 0 (n+1)) 6
  rw [show 41+533*↑(n+1:Nat)-41*↑(6:Nat)=site (distance n) by unfold site distance;omega] at h
  have u : Lower sea (site (distance n)) 0 := h.phase (by decide)
  have v : Lower (board n a) (site (distance n)) 0 := lower _ _ _
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=site (distance n)-k :=
    ⟨(site (distance n)-i).toNat,by omega⟩
  rw [u,v]

theorem calm : Quiet sea ∧ Steady sea := by
  have h : Fresh sea := normal (seaLower 0 0)
  rcases h.toReady.cases with z|⟨j,_,v⟩
  · exact z
  exact False.elim ((seaLower (13*j+3) 0).behind v.arrival.1)

theorem boundary (k : Nat) :
    ∃ n,k<rounds n ∧ (∀ a i,i≤(k:Int) → board n a i=sea i) ∧
      Sentry.flip (board n true) (site (distance n)+49)=board n false ∧
      Loss (board n true) (rounds n) ∧ Steady (board n false) :=
  ⟨k,by unfold rounds;omega,fun a i l=>extension k a i (by unfold site distance;omega),
    single k,(active k).2,(permanent k).2⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
