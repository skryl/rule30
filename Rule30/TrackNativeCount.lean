import Rule30.TrackNativeDivide

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

open Classical in
noncomputable def trit (u : Word) (a : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if Seen u a d then (trit u a d+1)%3 else trit u a d

variable {u : Word} (h : u≠[]) {a d e : Nat}

theorem skip (w : d≤e) (z : ∀i,d≤i → i<e → ¬Seen u a i) :
    trit u a e=trit u a d := by
  induction e with
  | zero => rw [show d=0 by omega]
  | succ e ih =>
    by_cases l : d=e+1
    · rw [l]
    rw [trit,if_neg (z _ (by omega) (by omega))]
    exact ih (by omega) (fun i v x => z i v (by omega))

include h in
theorem stationary (w : Seen u a d) :
    ∃j,3*u.length≤j ∧ d=stopDepth u j := by
  obtain ⟨s,z,_,p⟩ := w
  exact ⟨_,admitted z,p.unique (scan h z)⟩

include h in
theorem count (j : Nat) (r : 3*u.length≤j) (l : 2^j≤a) :
    trit u a (stopDepth u j)=j%3 := by
  induction j with
  | zero => have := List.length_pos_iff.mpr h;omega
  | succ j ih =>
    by_cases q : 3*u.length≤j
    · have z : 2^j<a := by rw [Nat.pow_succ] at l;have := Nat.two_pow_pos j;omega
      have x : Admitted u (2^j) := ⟨Nat.two_pow_pos _,Nat.pow_dvd_pow _ q⟩
      have y : Seen u a (stopDepth u j) :=
        ⟨_,x,z,by have f := scan h x;rw [levelAt] at f;exact f⟩
      have v := large h q
      have o := growing u (show j<j+1 by omega)
      rw [skip (d:=stopDepth u j+1) (by unfold stopDepth;omega) ?_,
        trit,if_pos y,ih q (by omega)]
      · omega
      intro d b l g
      obtain ⟨i,_,rfl⟩ := stationary h g
      unfold stopDepth at b l
      rcases Nat.lt_trichotomy i j with p|p|p
      · have := growing u p;omega
      · subst i;omega
      rcases Nat.lt_or_eq_of_le (show j+1≤i by omega) with k|k
      · have := growing u k;omega
      subst i;omega
    rw [skip (d:=0) (Nat.zero_le _) ?_,trit]
    · omega
    intro d _ b g
    obtain ⟨i,y,rfl⟩ := stationary h g
    rcases Nat.lt_or_eq_of_le (show j+1≤i by omega) with k|k
    · have := growing u k;unfold stopDepth at b;omega
    subst i;omega

end Rule30.TrackNative
