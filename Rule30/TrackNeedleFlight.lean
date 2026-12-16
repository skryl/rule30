import Rule30.TrackNeedleCursor

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {u : Word} (h : u≠[]) {t s r n : Nat} {z : Int}

include h in
theorem returns (b : Nat) (e : epoch u+t=2^r)
    (l : z≤↑(2^r:Nat)) (c : b=0 → z≤0)
    (y : (↑n:Int)=↑t-z+↑(2*2^r*b:Nat)) :
    Walk (reading u) b t z n := by
  induction b using Nat.strongRecOn generalizing t r z with
  | ind b ih =>
    by_cases f : b=0
    · subst b
      have := c rfl
      rw [Nat.mul_zero] at y
      exact .finish (by omega) (by omega)
    have g := safety (b:=b) (by omega) l
    refine Walk.move (by omega) (twice h e) ?_
    rw [Nat.add_sub_cancel_left]
    apply ih (b/2) (by omega) (r:=r+1)
    · rw [Nat.pow_succ];omega
    · rw [Nat.pow_succ];exact g.1
    · exact g.2
    rw [Nat.pow_succ,←balance]
    exact y

/-- Start immediately. The first record may coincide with the start.
The word b is half the even body of a nonempty appendant. -/
def Flight (p : Nat → Int) (b s n : Nat) :=
  ∃t,First (Record p) s t ∧ Walk p b t (↑(t-s)) n

theorem Flight.unique {p : Nat → Int} {b n m : Nat}
    (x : Flight p b s n) (y : Flight p b s m) : n=m := by
  obtain ⟨_,a,u⟩ := x
  obtain ⟨_,g,v⟩ := y
  have := a.unique g
  subst_vars
  exact u.unique v

include h in
theorem lands (w : Word) (l : w≠[]) (p : 2^r<2*(epoch u+s)) (a : epoch u+s≤2^r) :
    Flight (reading u) (body w/2) s (s+2^r*body w) := by
  have b : 0<body w/2 := by
    obtain ⟨d,v,rfl⟩ := List.exists_cons_of_ne_nil l
    rw [Queue.body];omega
  have z : epoch u+(2^r-epoch u)=2^r := by omega
  refine ⟨_,nextRecord h p a z,returns h _ z (by omega) (by omega) ?_⟩
  rw [Nat.mul_comm 2 (2^r),Nat.mul_assoc,Queue.twice]
  omega

end Rule30.TrackNeedle
