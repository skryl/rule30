import Rule30.CompassQueueBody

/-! A non-overlap property of the octal stream code. In particular
even arbitrarily long inputs cannot alias an accepted short trial. -/
namespace Rule30.TrackPairRead
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 3200000

def height (n : Nat) := 2^(3*n)

theorem up (n : Nat) : height (n+1)=8*height n := by
  rw [height,height,Nat.mul_succ,Nat.pow_add,Nat.mul_comm]

theorem digit (w v : Word) (e : body w=body v) : w=v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons c v => simp [body] at e;omega
  | cons b w ih =>
    cases v with
    | nil => simp [body] at e
    | cons c v =>
      rw [body,body] at e
      have a : b=c := by cases b <;> cases c <;> simp [Bool.toNat] at * <;> omega
      subst c
      rw [ih v (by omega)]

theorem noOverlap (w v h : Word) (k : Nat) (l : h.length=v.length)
    (e : body w+body v=body h+height (h.length+1)*k) : w=[] ∧ h=v := by
  cases w with
  | nil =>
    have a : body v<height h.length := by rw [l];exact Queue.bounded _
    by_cases g : k=0
    · subst k
      rw [body,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at e
      exact ⟨rfl,digit _ _ e.symm⟩
    have b : height h.length≤height h.length*k := Nat.le_mul_of_pos_right _ (by omega)
    rw [up,Nat.mul_assoc,body] at e
    omega
  | cons b w =>
    cases v with
    | nil =>
      have z : h=[] := by simpa using l
      subst h
      rw [body,body,up,Nat.mul_assoc] at e
      cases b <;> simp [Bool.toNat] at e <;> omega
    | cons c v =>
      cases h with
      | nil => simp at l
      | cons a h =>
        rw [body,body,body,List.length_cons,up,up,Nat.mul_assoc 8,Nat.mul_assoc 8] at e
        have r := Queue.twice w
        have s := Queue.twice v
        have t := Queue.twice h
        cases b <;> cases c <;> cases a <;> simp [Bool.toNat] at e <;> omega

theorem align (m k : Nat) (w v h : Word) (l : h.length=m+v.length)
    (e : body w+height m*body v=body h+height (h.length+1)*k) :
    h=w++v := by
  induction m generalizing w h with
  | zero =>
    rw [Nat.zero_add] at l
    rw [show height 0=1 from rfl,Nat.one_mul] at e
    obtain ⟨rfl,rfl⟩ := noOverlap w v h k l e
    rfl
  | succ m ih =>
    cases h with
    | nil => simp at l;omega
    | cons b h =>
      rw [List.length_cons] at l
      rw [up m,Nat.mul_assoc 8,body,List.length_cons,up (h.length+1),Nat.mul_assoc 8 (height (h.length+1)) k] at e
      cases w with
      | nil =>
        rw [body] at e
        cases b <;> simp [Bool.toNat] at e <;> omega
      | cons c w =>
        rw [body] at e
        have r : b=c := by cases b <;> cases c <;> simp [Bool.toNat] at * <;> omega
        subst c
        rw [List.cons_append,ih w h (by omega) (by omega)]

end Rule30.TrackPairRead
