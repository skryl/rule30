import Rule30.DoubleRelayBobbinTrackLatchStrobeAdvance

/-! A single extra octal digit suffices to avoid silent replacements
at the nineteen-command boundary. A valid Queue body never has digit
2. A silent replacement in the repeating orbit would force exactly
that value immediately above the normal sixty-bit comparison. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Guard
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (strobes)
open Interval (oddPart)
set_option Elab.async false

def extra (d : Nat) :=
  let q := oddPart d
  ((2^63-(gain q*q+4)%2^63)%2^63)/2^60

def refresh (d : Nat) :=
  classify d || ((decode d).isSome && decide (extra d≠2))

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem offset (live : ∀i,line p w i≠[]) (l : k+3≤t) (e : Nat) :
    let q := oddPart (2^e*(strobes p w t-strobes p w k))
    gain q*q+Queue.body (line p w k)+4=2^(3*(t-k))*(Queue.body (line p w t)+4) := by
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  have d := gap live (show k<t by omega) e
  have g : (factor (line p w k)*q+Queue.body (line p w k)+4)%512=0 := by
    unfold q
    rw [d]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 2 (show 9≤3*(t-k) by omega)) _)
  dsimp only
  rw [tuned _ q (positive live k) g]
  exact d

theorem ready (live : ∀i,line p w i≠[]) (l : k+21≤t) (e : Nat) :
    refresh (2^e*(strobes p w t-strobes p w k))=true := by
  rw [refresh,long live (show k+20≤t by omega),Bool.or_eq_true]
  right
  rw [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨rfl,?_⟩
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  have g : (gain q*q+Queue.body (line p w k)+4)%2^63=0 := by
    unfold q
    rw [offset live (show k+3≤t by omega) e]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _)
  have a := octal_digit ((line p w k).drop 20)
  rw [←octal] at a
  change ((2^63-(gain q*q+4)%2^63)%2^63)/2^60≠2
  omega

private theorem leading (v : Word) (l : 2≤v.length) (h : Interval.terminal v)
    (e : v.head?=some true) : Queue.body v%64=38 := by
  cases v with
  | nil => contradiction
  | cons a v =>
    cases v with
    | nil => contradiction
    | cons b v =>
      have c := h.2
      rw [show Shape.highs (a::b::v)=Shape.highs [a,b]+Shape.highs v
        from Shape.highs_add [a,b] v] at c
      have x : a=true := Option.some.inj e
      subst a
      cases b
      · simp [Queue.body,Bool.toNat];omega
      change 2+Shape.highs v=1 at c
      omega

variable {P v : Word} {H : Prop}

theorem blocked (h : Emitter P v H) (e : Nat) (l : k+19=t)
    (x : Interval.terminal (line (table P) (Weave.input v) k))
    (y : Interval.terminal (line (table P) (Weave.input v) t))
    (a : High (initial P v) t) :
    extra (2^e*(strobes (table P) (Weave.input v) t-strobes (table P) (Weave.input v) k))=2 := by
  let p := table P
  let w := Weave.input v
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  have z : ∀i,line p w i≠[] := h.ongoing
  have d : gain q*q+Queue.body (line p w k)+4=2^57*(Queue.body (line p w t)+4) := by
    have g := offset z (show k+3≤t by omega) e
    rw [show t-k=19 by omega] at g
    exact g
  have b : Queue.body (line p w k)<2^57 := Nat.lt_of_lt_of_le (Queue.bounded _)
    (Nat.pow_le_pow_right (by decide) (by have u : (line p w k).length<20 := x.1;omega))
  have g : Queue.body (line p w t)%64=38 :=
    leading _ (Nat.le_trans (by decide) (width h t)) y a
  change ((2^63-(gain q*q+4)%2^63)%2^63)/2^60=2
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Guard
