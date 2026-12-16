import Rule30.TrackFlagGlideArithmetic

/-! A monotone path. Encode the three appointment kinds by two
extra approach steps, then take a single step of length one. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Raw (gap margin drop slotAt)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def pulse (p : CTS.Program) (s d t : Nat) :=
  let D := gap p+d
  if s≤t then D-(t-s)
  else if s=t+1 then D
  else if s=t+2 then (if drop p s=2 then D+1 else D-1)
  else if drop p s=3 then D-(s-1-t)
  else D-(s-3-t)

variable {p : CTS.Program} {e s d r k t : Nat}

theorem reach (y : 0<pulse p s d t) :
    t<s+gap p+d ∧ s≤t+gap p+d+2 := by
  have f : 4≤gap p := Nat.le_add_left ..
  simp only [pulse] at y
  split at y
  · omega
  split at y
  · omega
  split at y
  · omega
  split at y <;> omega

theorem covered (h : Event p e s d) (y : 0<pulse p s d t) :
    slotAt p t=e ∧ slotAt p (t+1)=e := by
  have a := reach y
  have b := h.distance
  have c := h.room.1
  have w := margin p
  have q := wide p
  have l : start e≤(t+gap p)/P p := (Nat.le_div_iff_mul_le (pos p)).mpr (by
    rw [Nat.mul_comm]
    cases h with
    | reset z =>
      change P p*start _≤_
      simp only [pulse,Raw.reset,if_true] at y
      have f : 4≤gap p := Nat.le_add_left ..
      unfold beginAt at *
      split at y
      · omega
      split at y
      · omega
      split at y
      · omega
      omega
    | photo z i v u =>
      have g := Nat.mul_le_mul_left (P p) (margins u.2 i v).1
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at g
      have z := Nat.mul_le_mul_right (slot (panel p) z i) q
      omega)
  have u : (t+1+gap p)/P p<start (e+1) := (Nat.div_lt_iff_lt_mul (pos p)).mpr (by
    rw [Nat.mul_comm]
    cases h with
    | reset z =>
      have f : P p*start (base (panel p) z+1)=4*(P p*beginAt p z) := by
        rw [beginAt,start,start,Nat.pow_succ]
        ac_rfl
      rw [f]
      have j : 0<beginAt p z := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
      have := Nat.le_mul_of_pos_right (P p) j
      omega
    | photo z i v x =>
      have g := Nat.mul_le_mul_left (P p) (margins x.2 i v).2
      change P p*(day p z i v+slot (panel p) z i+1)≤_ at g
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at g
      have := Nat.mul_le_mul_right (slot (panel p) z i) q
      omega)
  have x : (t+gap p)/P p≤(t+1+gap p)/P p := (Nat.le_div_iff_mul_le (pos p)).mpr
    (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))
  exact ⟨readEpoch l (by omega),readEpoch (by omega) u⟩

theorem home (h : Event p e s d) : slotAt p s=e :=
  (covered h (by simp [pulse,Raw.gap];omega)).1

def lag (p : CTS.Program) (t : Nat) :=
  let e := slotAt p t
  ramps p (pulse p) e t (label (panel p) e)

def path (p : CTS.Program) (t : Nat) : Int :=
  Queue.stop p+1+↑t-↑(lag p t)

def address (p : CTS.Program) (t : Nat) : Int :=
  Queue.stop p+1+↑t-↑(calculate p (pulse p) (slotAt p t) t)

theorem addressCorrect (p : CTS.Program) : address p=path p := by
  funext t
  rw [address,calculateCorrect]
  rfl

end Rule30.TrackFlag.Glide.Cruise
