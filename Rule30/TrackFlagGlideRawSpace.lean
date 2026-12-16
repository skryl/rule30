import Rule30.TrackFlagGlideHeader

/-! A clockless version. Excursions start and finish in the blank
region. The reset and the two photographic events are far enough
apart to carry three different one-step velocity signals. -/
namespace Rule30.TrackFlag.Glide.Raw
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

def gap (p : CTS.Program) := (Queue.data p).length+4

theorem margin (p : CTS.Program) : 4*gap p+4≤P p := by
  change 4*((Queue.data p).length+4)+4≤
    (2*2^((Queue.data p).length+2-3))*2^4
  have h := Nat.lt_two_pow_self (n:=(Queue.data p).length+2-3)
  omega

def drop (p : CTS.Program) (s : Nat) :=
  let k := s/P p%3
  if k=0 then 3 else if k=1 then 2 else 0

theorem reset (p : CTS.Program) (z : Word) : drop p (P p*beginAt p z)=3 := by
  simp only [drop,Nat.mul_div_cancel_left _ (pos p),zero,if_true]

theorem photo (p : CTS.Program) (z : Word) (i : Nat) (b : Bool) :
    drop p (P p*day p z i b)=if b then 0 else 2 := by
  have v : day p z i b%3=if b then 2 else 1 := signs ..
  cases b <;> simp [drop,Nat.mul_div_cancel_left _ (pos p),v]

theorem less (p : CTS.Program) (s : Nat) : drop p s≤3 := by
  unfold drop
  dsimp
  split
  · decide
  split <;> decide

def pulse (p : CTS.Program) (s d t : Nat) :=
  if t<s then gap p+d-drop p s-(s-1-t) else gap p+d-(t-s)

def slotAt (p : CTS.Program) (t : Nat) := block p (t+gap p)

variable {p : CTS.Program} {e s d r k t : Nat}

theorem reach (y : 0<pulse p s d t) :
    t<s+gap p+d ∧ s≤t+gap p+d := by
  unfold pulse at y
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
    unfold pulse at y
    cases h with
    | reset z =>
      change P p*start _≤_
      split at y <;> unfold beginAt at * <;> omega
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
  (covered h (by rw [pulse,if_neg (Nat.lt_irrefl _),Nat.sub_self,Nat.sub_zero,gap];omega)).1

def half (p : CTS.Program) (e : Nat) := P p*4^e

theorem window (h : Event p e s d) :
    (s=3*half p e ∧ d=0) ∨
    (5*half p e≤s ∧ s<8*half p e ∧ d≠0 ∧ drop p s=2) ∨
    (9*half p e≤s ∧ s<12*half p e ∧ d≠0 ∧ drop p s=0) := by
  cases h with
  | reset z =>
    left
    exact ⟨by rw [beginAt,start,half];ac_rfl,rfl⟩
  | photo z i b l =>
    have f := early l.2 i b
    have g := Nat.mul_le_mul_left (4^(slot (panel p) z i))
      (show (if b then 9 else 5)≤(if b then 11 else 7)-date p z b%3 by split <;> omega)
    have m := Nat.mul_le_mul_left (4^(slot (panel p) z i))
      (show (if b then 11 else 7)-date p z b%3≤(if b then 11 else 7) by omega)
    have lo : (if b then 9 else 5)*4^(slot (panel p) z i)≤day p z i b := by
      cases b <;> simp only [day,appointed,Bool.false_eq_true,if_true,if_false] at * <;> omega
    have hi : day p z i b<(if b then 12 else 8)*4^(slot (panel p) z i) := by
      cases b <;> simp only [day,appointed,Bool.false_eq_true,if_true,if_false] at * <;> omega
    have a := Nat.mul_le_mul_left (P p) lo
    have c := Nat.mul_lt_mul_of_pos_left hi (pos p)
    rw [Nat.mul_left_comm] at a c
    rw [photo]
    unfold half
    cases b
    · exact .inr (.inl ⟨a,c,Nat.succ_ne_zero _,rfl⟩)
    exact .inr (.inr ⟨a,c,Nat.succ_ne_zero _,rfl⟩)

end Rule30.TrackFlag.Glide.Raw
