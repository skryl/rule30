import Rule30.DoubleRelayBobbinTrackLatchStrobeParse

/-! Once the later endpoint lies in the terminal orbit a successful parse
spans at least nineteen real commands. If both endpoints are terminal and it fails to signal, it
spans exactly nineteen commands and ends on a positive bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (strobes)
open Interval (oddPart)
set_option Elab.async false

theorem parsed_match (d : Nat) {v : Word} (p : decode d=some v) : Match d v := by
  have f := (Interval.body_parse _ _ p).1
  unfold residue at f
  have a : (gain (oddPart d)*oddPart d+Queue.body v+4)%2^60=0 := by omega
  rw [agrees _ _ a] at a
  exact a

private theorem digits (v : Word) (l : 2≤v.length) (t : Interval.terminal v) :
    Queue.body v%64=36 ∨ Queue.body v%64=38 ∨ Queue.body v%64=52 := by
  cases v with
  | nil => contradiction
  | cons a v =>
    cases v with
    | nil => contradiction
    | cons b v =>
      have e := t.2
      rw [show Shape.highs (a::b::v)=Shape.highs [a,b]+Shape.highs v
         from Shape.highs_add [a,b] v] at e
      cases a <;> cases b <;>
        simp [Queue.body,Bool.toNat] <;> first | omega | change 2+Shape.highs v=1 at e;omega

private theorem incompatible (u v : Word) (l : 2≤v.length) (t : Interval.terminal v) :
    ¬64∣Queue.body u+(Queue.body v+4) := by
  have a := digits _ l t
  cases u with
  | nil => rw [Queue.body];omega
  | cons b u =>
    cases u with
    | nil => cases b <;> simp [Queue.body,Bool.toNat] <;> omega
    | cons d u => cases b <;> cases d <;> simp [Queue.body,Bool.toNat] <;> omega

variable {P v : Word} {H : Prop} {k t : Nat}

theorem nineteen (h : Emitter P v H) (l : k<t) (e : Nat)
    (b : Interval.terminal (line (table P) (Weave.input v) t))
    (d : (decode (2^e*(strobes (table P) (Weave.input v) t-
        strobes (table P) (Weave.input v) k))).isSome=true) : k+19≤t := by
  let p := table P
  let w := Weave.input v
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  have c : ∀i,line p w i≠[] := h.ongoing
  have s : 5≤(line p w k).length := width h _
  have z : 5≤(line p w t).length := width h _
  obtain ⟨u,f⟩ := Option.isSome_iff_exists.mp d
  have r : (factor u*q+Queue.body u+4)%2^60=0 := parsed_match _ f
  have y : 3≤t-k := by
    apply Nat.le_of_not_lt
    intro g
    obtain ⟨m,w⟩ := partial_gap c l e (by omega)
    exact too_short _ _ _ _ _ s (by omega) (by omega) w r
  have j := gap c l e
  have g : (factor (line p w k)*q+Queue.body (line p w k)+4)%512=0 := by
    unfold q
    rw [j]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 2 (show 9≤3*(t-k) by omega)) _)
  have tuned' := tuned _ _ (positive c k) g
  have m : (gain q*q+Queue.body u+4)%2^60=0 := by
    have g' : Queue.body u = (2^60-(gain q*q+4)%2^60)%2^60 := (Interval.body_parse _ _ f).1
    omega
  rw [tuned'] at m
  apply Nat.le_of_not_lt
  intro x
  by_cases d' : t-k<(line p w k).length
  · obtain ⟨n,v⟩ := partial_gap c l e (Nat.le_of_lt d')
    exact no_borrow _ _ _ _ _ (by omega) d' (Or.inl (by omega)) v m
  have y' := (same_prefix _ _ _ _ _ (by omega) (by omega) j m).2
  exact incompatible _ (line p w t) (by omega) b
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 6≤60-3*(t-k) by omega)) y')

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
