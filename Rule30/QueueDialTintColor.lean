import Rule30.QueueDialTintRecord

/-! Count previously activated stations modulo three while moving
west along one diagonal. Carry the first mismatch's incoming residue
and its first-visit bit to every station farther west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

def color (s : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if past p w m s then (color s m+1)%3 else color s m

theorem finite (s m : Nat) : color p w s m<3 := by
  induction m with
  | zero => rw [color];decide
  | succ m ih => rw [color];split <;> omega

theorem steady (s a b : Nat) (l : a≤b)
    (h : ∀m,a≤m → m<b → past p w m s≠true) : color p w s b=color p w s a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    rw [color,if_neg (h _ (by omega) (by omega))]
    exact ih (by omega) (fun m k y => h m k (by omega))

theorem later (i : Nat) : power p w i<power p w (i+1) := by
  have e : power p w (i+1)=power p w i*2 := by
    rw [power,rank,←Nat.add_assoc,Nat.pow_succ,power,rank]
  have := positive p w i;omega

theorem label (s i : Nat) (h : power p w i≤s) :
    color p w s (depth p w i)=i%3 := by
  induction i with
  | zero =>
    have e : color p w s (depth p w 0)=color p w s 0 := by
      apply steady _ _ _ _ _ (Nat.zero_le _)
      intro m _ k u
      obtain ⟨j,_,g⟩ := (marked p w m s).mp u
      cases j with
      | zero => omega
      | succ j =>
        have := ordered p w (show 0<j+1 by omega)
        omega
    rw [e];rfl
  | succ i ih =>
    have g := ordered p w (show i<i+1 by omega)
    have u := later p w i
    have e : color p w s (depth p w (i+1))=color p w s (depth p w i+1) := by
      apply steady _ _ _ _ _ (by omega)
      intro m a b f
      obtain ⟨j,_,k⟩ := (marked p w m s).mp f
      rcases Nat.lt_trichotomy j i with l|l|l
      · have := ordered p w l;omega
      · subst j;omega
      rcases Nat.eq_or_lt_of_le (show i+1≤j by omega) with y|y
      · subst j;omega
      have := ordered p w y;omega
    rw [e,color,if_pos ((first p w s i).mpr (by omega)),ih (by omega)]
    omega

abbrev Packet := Nat × Bool

def relay (s : Nat) : Nat → Option Packet
  | 0 => none
  | m+1 =>
    if flash p w s m then some (color p w s m,!past p w m s)
    else relay s m

theorem emits (s i d m : Nat) (f : s=power p w i*(2*d+1)) :
    flash p w s m=true ↔ m=depth p w i := by
  constructor
  · intro h
    rw [flash,Bool.and_eq_true] at h
    exact (pulse p w s m i d f).mp h.2
  rintro rfl
  exact (tagged p w s _).mpr ⟨i,d,f,rfl⟩

theorem fresh (s i d : Nat) (f : s=power p w i*(2*d+1)) :
    (!past p w (depth p w i) s)=decide (d=0) := by
  by_cases z : d=0
  · have a : s=power p w i := by simp [f,z]
    have h : past p w (depth p w i) s=false :=
      Bool.eq_false_iff.mpr (fun g => by have := (first p w s i).mp g;omega)
    simp [h,z]
  have a : power p w i<s := by
    rw [f]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<2*d+1 by omega) (positive p w i)
  rw [(first p w s i).mpr a,decide_eq_false z];rfl

theorem forwarded (s i d n : Nat) (f : s=power p w i*(2*d+1)) (h : depth p w i<n) :
    relay p w s n=some (i%3,decide (d=0)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [relay]
    by_cases e : n=depth p w i
    · subst n
      have a : power p w i≤s := f ▸ Nat.le_mul_of_pos_right _ (by omega)
      rw [if_pos ((emits p w s i d _ f).mpr rfl),label p w s i a,fresh p w s i d f]
    rw [if_neg (fun g => e ((emits p w s i d _ f).mp g))]
    exact ih (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
