import Rule30.CouplerFit

/-! No earlier aligned full clearance can substitute for the chosen
one. All later eligible contacts form one arithmetic progression. -/
namespace Rule30.Coupler.Corridor.Fit
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 210000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase
open Trail (rankAt)

def Legal (n e r d s : Nat) :=
  threshold n r≤length d ∧ length d=2^74*s ∧ step n∣e+s

variable {n e r d s : Nat}

theorem selected (h : e≤step n) (r : Nat) :
    Legal n e r (depthAt n e r) (elapsedAt n e r) := by
  have t := (calibration n e r h).2
  obtain ⟨l,g⟩ := enough n e r h
  exact ⟨t.symm ▸ l,t,_,g⟩

private theorem progression (k m g : Nat) (a : g<k) (c : m≤g+33)
      (z : (31*(k%33))%33=(31*(m%33))%33) : k=m+33*((k-m)/33) := by
    have hz : k%33=m%33 := by
      have ht := congrArg (fun x => (16*x)%33) z
      have hg (q : Nat) : 16*(31*(q%33)%33)%33=q%33 := by
        rw [Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod,←Nat.mul_assoc,
          Nat.mul_mod (16*31),show 16*31%33=1 by decide,Nat.one_mul,Nat.mod_mod,Nat.mod_mod]
      exact (hg k).symm.trans (ht.trans (hg m))
    omega

private theorem window (n e r : Nat) : multiple n e r≤gate n r+33 := by
  unfold multiple shift
  omega

theorem differs (g : Legal n e r d s) (p : 0<e) :
    ∃ l,e+s=step n*(multiple n e r+33*l) := by
  obtain ⟨v,t,k,a⟩ := g
  have f : gate n r<k := by
    rw [t,threshold] at v
    have y := Nat.le_of_mul_le_mul_left v (by decide : 0<2^74)
    have l : step n*gate n r<e+s := Nat.lt_of_le_of_lt y (Nat.lt_add_of_pos_left p)
    rw [a] at l
    exact Nat.lt_of_mul_lt_mul_left l
  have u := exactMod n e r
  have b : (2^74*(step n*k))%33=(2^74*e+2)%33 := by
    rw [←a,Nat.mul_add,←t,length]
    rw [Nat.add_comm (33*d),←Nat.add_assoc,Nat.add_mul_mod_self_left]
  rw [←Nat.mul_assoc,Nat.mul_mod,coefficient] at u b
  have z : (31*(k%33))%33=(31*(multiple n e r%33))%33 := b.trans u.symm
  exact ⟨(k-multiple n e r)/33,a.trans (congrArg (fun j => step n*j)
    (progression k (multiple n e r) (gate n r) f (window n e r) z))⟩

theorem schedule (h : e≤step n) (p : 0<e) (t : length d=2^74*s) :
    Legal n e r d s ↔ ∃ l,s=elapsedAt n e r+step n*(33*l) := by
  have g := (enough n e r h).2
  constructor
  · intro v
    obtain ⟨l,a⟩ := differs v p
    rw [Nat.mul_add,←g] at a
    exact ⟨l,by omega⟩
  rintro ⟨l,v⟩
  refine ⟨?_,t,multiple n e r+33*l,?_⟩
  · rw [t,v]
    exact Nat.le_trans (enough n e r h).1 (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  rw [v,←Nat.add_assoc,g,←Nat.mul_add]

theorem least (h : e≤step n) (p : 0<e) (g : Legal n e r d s) :
    depthAt n e r≤d ∧ elapsedAt n e r≤s := by
  obtain ⟨l,b⟩ := (schedule h p g.2.1).mp g
  have v : elapsedAt n e r≤s := by omega
  have y := Nat.mul_le_mul_left (2^74) v
  rw [←g.2.1,←(calibration n e r h).2,length,length] at y
  exact ⟨by omega,v⟩

end Rule30.Coupler.Corridor.Fit
