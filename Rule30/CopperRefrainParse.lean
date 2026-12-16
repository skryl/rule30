import Rule30.CopperRefrainAnchor
import Rule30.CopperGuardBeaconParse

/-! Each moving row still identifies exactly one command and tape. A single inversion of the raw head rejects every parse retaining that head at that rank. -/
namespace Rule30.Copper.Refrain
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Queue.Binary (bits capacity)
variable (c : Clock)

def stamp (j : Nat) (w : Word) := slack c j+age j w

def accepts (m : Nat) (y : Row) (j : Nat) (w : Word) :=
  c.check y (stamp c j w) (bits c m j w) &&
    match w with
    | [] => true
    | b::_ => y (c.tap (j+1))==b

variable {i k j m n : Nat} {b : Bool} {u v : Word}

theorem veto (y : Row) (e : y (c.tap (k+1))≠b) :
    accepts c m y k (b::v)=false := by
  simp [accepts,e]

theorem residue (h : i≤j) (u : Word) : stamp c j u%2^(i+1)=age j u%2^(i+1) := by
  have d : 2^(i+1)∣slack c j :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  obtain ⟨z,e⟩ := d
  rw [stamp,e,Nat.add_comm,Nat.add_mul_mod_self_left]

theorem rank
    (e : stamp c j u%2^bits c m k v=stamp c k v%2^bits c m k v) : j=k := by
  have a (r : Nat) (l : r≤j) (q : r≤k) :
      age j u%2^(r+1)=age k v%2^(r+1) := by
    have d : 2^(r+1) ∣ 2^bits c m k v := Nat.pow_dvd_pow _ (by unfold bits;omega)
    rw [←residue c l,←residue c q,←Nat.mod_mod_of_dvd _ d,e,Nat.mod_mod_of_dvd _ d]
  rcases Nat.le_total j k with h|h
  · have r := (a j (Nat.le_refl _) h).symm
    rw [Queue.Binary.digit] at r
    exact (GuardSentinel.rankFixed r).symm
  have r := a k h (Nat.le_refl _)
  rw [Queue.Binary.digit] at r
  exact GuardSentinel.rankFixed r

theorem parsed (e : c.E+n=age j u) (l : u.length≤capacity c m j) (k : Nat) (v : Word) :
    accepts c m (c.row (n+slack c j)) k v=true ↔ j=k ∧ v=u := by
  rw [accepts.eq_def,Bool.and_eq_true,c.test,←Nat.add_assoc,e,Nat.add_comm (age j u)]
  constructor
  · rintro ⟨h,_⟩
    obtain rfl := rank c (j:=j) (u:=u) h
    rw [stamp,GuardBeacon.cancel] at h
    exact (Queue.Binary.compare l).mp h
  rintro ⟨rfl,rfl⟩
  refine ⟨rfl,?_⟩
  cases v with
  | nil => rfl
  | cons b v => exact beq_iff_eq.mpr (raw c e)

end Rule30.Copper.Refrain
