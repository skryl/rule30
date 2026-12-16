import Rule30.DoubleRelayBobbinTrackLatchStrobePrefix

/-! Exclude a false record when a measured interval ends before
consuming the earlier tape. In the first two commands the high
octal digit would be 7. For longer intervals the candidate would
have to include a carry incompatible with any Queue body. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

private theorem no_seven (v : Word) (q : Nat) (d : q%4096<128) :
    (factor v*q+Queue.body v+4)%2^60≠0 := by
  have p := octal_digit (v.drop 3)
  have t := octal_digit (v.drop 4)
  rw [←octal] at p t
  have a : Queue.body v%4096<3584 := by omega
  have b : Queue.body v%32768<28672 := by omega
  unfold factor
  split <;> omega

theorem too_short (u v : Word) (q z m : Nat) (l : 5≤u.length) (h : 1≤z) (s : z≤2)
    (f : factor u*q+Queue.body (u.take z)+4=2^(3*z)*(4+2^(3*(u.length-z)+1)*m)) :
    (factor v*q+Queue.body v+4)%2^60≠0 := by
  have d : 2^16∣2^(3*z+ (3*(u.length-z)+1)) := Nat.pow_dvd_pow _ (by omega)
  obtain ⟨c,e⟩ := d
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,e,Nat.mul_assoc] at f
  have b := Queue.bounded (u.take z)
  rw [List.length_take,Nat.min_eq_left (by omega)] at b
  apply no_seven
  unfold factor at f
  have : z=1 ∨ z=2 := by omega
  rcases this with rfl|rfl <;> split at f <;> omega

theorem no_borrow (u v : Word) (q z m : Nat) (s : z<20)
    (l : z<u.length) (w : z<19 ∨ v.length<20)
    (f : factor u*q+Queue.body (u.take z)+4=2^(3*z)*(4+2^(3*(u.length-z)+1)*m)) :
    (factor u*q+Queue.body v+4)%2^60≠0 := by
  intro h
  obtain ⟨c,e⟩ := Nat.dvd_of_mod_eq_zero h
  have a : Queue.body v+2^(3*z)*(4+2^(3*(u.length-z)+1)*m) =
      Queue.body (u.take z)+2^60*c := by omega
  rw [show (60:Nat)=3*z+(60-3*z) by omega,Nat.pow_add 2 (3*z) (60-3*z),Nat.mul_assoc (2^(3*z)) (2^(60-3*z))] at a
  have b := Queue.bounded (u.take z)
  rw [List.length_take,Nat.min_eq_left (by omega)] at b
  have g := congrArg (fun i : Nat => i/2^(3*z)) a
  dsimp only at g
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt b,octal] at g
  obtain ⟨r,y⟩ := Nat.pow_dvd_pow 2 (show 4≤3*(u.length-z)+1 by omega)
  rw [y,Nat.mul_assoc] at g
  by_cases x : z=19
  · subst z
    rw [List.drop_eq_nil_of_le (by omega),Queue.body] at g
    omega
  obtain ⟨d,n⟩ := Nat.pow_dvd_pow 2 (show 4≤60-3*z by omega)
  rw [n,Nat.mul_assoc] at g
  have := octal_digit (v.drop z)
  omega

theorem more_highs (u v : Word) (q z n : Nat) (s : z<20) (l : u.length≤z)
    (f : factor u*q+Queue.body u+4=2^(3*z)*n)
    (h : (factor u*q+Queue.body v+4)%2^60=0) :
    Shape.highs u≤Shape.highs v := by
  obtain ⟨c,e⟩ := Nat.dvd_of_mod_eq_zero h
  have a : Queue.body v+2^(3*z)*n=Queue.body u+2^60*c := by omega
  rw [show (60:Nat)=3*z+(60-3*z) by omega,Nat.pow_add 2 (3*z) (60-3*z),Nat.mul_assoc (2^(3*z)) (2^(60-3*z))] at a
  have g := congrArg (fun i : Nat => i%2^(3*z)) a
  dsimp only at g
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
  exact prefix_highs u v z l g.symm

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
