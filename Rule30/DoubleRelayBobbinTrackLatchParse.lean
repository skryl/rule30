import Rule30.DoubleRelayBobbinTrackLatchParity

/-! A computable decoder using the low sixty bits of the odd part of
a measured interval. A full twenty-symbol result is a prefix. Shorter
results recover the whole tape. Failure means too few commands elapsed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (starts)
set_option Elab.async false

def parse : Nat → Nat → Option Word
  | 0, x => if x=0 then some [] else none
  | n+1, x =>
    if x=0 then some []
    else if x%8=4 ∨ x%8=6 then
      (parse n (x/8)).map (fun w => decide (x%8=6)::w)
    else none

theorem parse_body (u : Word) (n : Nat) (h : u.length≤n) :
    parse n (Queue.body u)=some u := by
  induction u generalizing n with
  | nil => cases n <;> rfl
  | cons b u ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.length_cons] at h
      rw [Queue.body,parse,if_neg (by omega)]
      rw [show (4+2*b.toNat+8*Queue.body u)/8=Queue.body u by
            cases b <;> simp [Bool.toNat] <;> omega,ih n (by omega)]
      cases b <;> simp [Bool.toNat,Nat.add_mul_mod_self_left]

theorem body_parse (x n : Nat) {u : Word} (h : parse n x=some u) :
    Queue.body u=x ∧ u.length≤n := by
  induction n generalizing x u with
  | zero =>
    rw [parse] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst u;subst x;exact ⟨rfl,Nat.le_refl _⟩
    contradiction
  | succ n ih =>
    rw [parse] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst u;subst x;exact ⟨rfl,Nat.zero_le _⟩
    split at h
    · cases a : parse n (x/8) with
      | none => simp [a] at h
      | some v =>
        rw [a] at h
        change some (decide (x%8=6)::v)=some u at h
        simp only [Option.some.injEq] at h
        subst u
        obtain ⟨p,q⟩ := ih (x/8) a
        rw [Queue.body,p,List.length_cons]
        refine ⟨?_,Nat.succ_le_succ q⟩
        by_cases r : x%8=6 <;> simp [r,Bool.toNat] <;> omega
    contradiction

def residue (t : Nat) := (2^60-(oddPart t+1)%2^60)%2^60
def decode (t : Nat) := parse 20 (residue t)

theorem decode_match (t : Nat) {v : Word} (h : decode t=some v) : Match t v := by
  have e := (body_parse _ _ h).1
  rw [Match,e,residue]
  omega

theorem body_take (u : Word) (n : Nat) :
    Queue.body u%2^(3*n)=Queue.body (u.take n) := by
  by_cases h : n≤u.length
  · have a := Queue.append (u.take n) (u.drop n)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left h] at a
    have b := Queue.bounded (u.take n)
    rw [List.length_take,Nat.min_eq_left h] at b
    rw [a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  have b := Nat.lt_of_lt_of_le (Queue.bounded u)
    (Nat.pow_le_pow_right (by decide : 0<2) (show 3*u.length≤3*n by omega))
  rw [List.take_of_length_le (by omega : u.length≤n),Nat.mod_eq_of_lt b]

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem decoded_prefix (live : ∀i,line p w i≠[]) (l : k<t) (e : Nat) :
    decode (2^e*(starts p w t-starts p w k)) =
      if k+20≤t then some ((line p w k).take 20) else none := by
  split
  · rename_i d
    have g := gap live l e
    have a : (oddPart (2^e*(starts p w t-starts p w k))+Queue.body (line p w k)+1)%2^60=0 := by
      rw [g]
      exact Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _)
    have z : residue (2^e*(starts p w t-starts p w k))=Queue.body (line p w k)%2^60 := by
      rw [residue]
      omega
    rw [decode,z,body_take (line p w k) 20]
    exact parse_body _ _ (by rw [List.length_take];exact Nat.min_le_left _ _)
  · rename_i d
    cases h : decode (2^e*(starts p w t-starts p w k)) with
    | none => rfl
    | some v => exact False.elim (d (separated live l e (decode_match _ h)))

end Rule30.DoubleRelay.Bobbin.Track.Latch.Interval
