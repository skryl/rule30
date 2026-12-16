import Rule30.TrackPointerTiming

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {u : Word} (h : u≠[]) {t j : Nat} {b : Bool} {v : Word}

include h in
/-- At the first hit we already know enough to send any particle that
would have to precede the decision. In particular, the speculative case
of a first-hit record on a low head is impossible. -/
theorem early (e : epoch u+t=launch j (b::v)) :
    Record (reading u) (t+2^j) ↔ b=true ∧ v=[] := by
  cases b
  · have a : epoch u+(t+3*2^j)=launch (j+3) v := by rw [←Nat.add_assoc,e,long]
    have x := Nat.two_pow_pos j
    have k := (full (j+3) v).2
    have p := (full j (false::v)).1
    have f : limit j (false::v)=limit (j+3) v := by
      rw [Queue.limit,Queue.limit,List.length_cons];omega
    rw [f] at p
    refine iff_of_false ?_ (by simp)
    intro q
    exact thin (s:=epoch u+(t+2^j)) (r:=limit (j+3) v) (by omega) (by omega)
      ((exactRecord h).mp q)
  have a : epoch u+(t+2^j)=launch (j+3) v := by rw [←Nat.add_assoc,e,short]
  simpa using (empty h _ _ a)

include h in
/-- There need be no particle in flight on a rejected write.
A confirmed high uses exactly the next two records. -/
theorem arm (e : epoch u+t=launch j (true::v)) (w : Word) (l : w≠[]) :
    Timer (reading u) (trips w) (t+2^j) (t+3*2^j)
      (t+3*2^j+2^(limit (j+3) v)*body w) := by
  have a : epoch u+(t+2^j)=launch (j+3) v := by rw [←Nat.add_assoc,e,short]
  have z := full (j+3) v
  rw [←a] at z
  let r := 2^(limit (j+3) v)-epoch u
  have k : epoch u+r=2^(limit (j+3) v) := Nat.add_sub_of_le
    (Nat.le_trans (Nat.le_add_right _ _) z.2)
  have x := Nat.two_pow_pos j
  refine timing h w l z.1 z.2 k ?_ ?_
  · by_cases f : v=[]
    · subst v
      rw [Queue.vacant] at a
      have p : limit (j+3) []=j+3 := by simp [Queue.limit]
      rw [p] at k
      left;omega
    have := reserve j v f
    right;omega
  have y := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show j+3≤limit (j+3) v from Nat.le_add_right _ _)
  rw [Nat.pow_add,show (2:Nat)^3=8 by decide] at y
  omega

end Rule30.TrackPointer
