import Rule30.DoubleRelayBobbinTrackLatchInterval

/-! Any pair of reported launch timestamps can be compared directly.
In the first omitted octal position the later launch contributes an odd
digit. A queue body has only even octal digits, so no interval shorter
than the tested precision can pass as a complete body. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (starts)
set_option Elab.async false

private theorem tail (u : Word) : Queue.body u/8=Queue.body u.tail := by
  cases u with
  | nil => rfl
  | cons b u =>
    rw [Queue.body,List.tail_cons]
    cases b <;> simp [Bool.toNat] <;> omega

theorem parity (u v : Word) (n a b : Nat)
    (h : Queue.body u+2^(3*n)*a=Queue.body v+2^(3*n)*b) : a%2=b%2 := by
  induction n generalizing u v with
  | zero =>
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul] at h
    have q := Queue.twice u
    have r := Queue.twice v
    omega
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega,Nat.pow_add,show 2^3=8 by rfl,
      Nat.mul_assoc,Nat.mul_assoc] at h
    have e := congrArg (fun i : Nat => i/8) h
    dsimp only at e
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.add_mul_div_left _ _ (by decide),
      tail,tail] at e
    exact ih _ _ e

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem separated (live : ∀i,line p w i≠[]) (l : k<t) (e : Nat) {v : Word}
    (h : Match (2^e*(starts p w t-starts p w k)) v) : k+20≤t := by
  by_cases d : k+20≤t
  · exact d
  have a := gap live l e
  have b := Nat.dvd_of_mod_eq_zero h
  have z := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3*(t-k)+1≤60 by omega)) b
  obtain ⟨x,r⟩ := z
  rw [Nat.pow_succ,Nat.mul_assoc] at r
  have f := parity v (line p w k) (t-k) (Queue.body (line p w t)+1) (2*x) (by omega)
  have u := Queue.twice (line p w t)
  omega

theorem recover (live : ∀i,line p w i≠[]) (l : k<t) (e : Nat) {v : Word}
    (s : v.length<20) :
    Match (2^e*(starts p w t-starts p w k)) v ↔ k+20≤t ∧ line p w k=v := by
  constructor
  · intro h
    have d := separated live l e h
    exact ⟨d,(decoded live d e s).mp h⟩
  rintro ⟨d,q⟩
  exact (decoded live d e s).mpr q

end Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
