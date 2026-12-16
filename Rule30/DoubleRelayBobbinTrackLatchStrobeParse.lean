import Rule30.DoubleRelayBobbinTrackLatchStrobeRecover
import Rule30.DoubleRelayBobbinTrackLatchParse

/-! A computable strobe test. Use the two possible normalization
factors according to six low bits, then read at most twenty octal
digits once. The detector receives only the measured interval. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (strobes)
open Interval (oddPart parse)
set_option Elab.async false

def gain (q : Nat) := if q%64=35 ∨ q%64=43 ∨ q%64=59 then 2 else 8
def residue (d : Nat) := (2^60-(gain (oddPart d)*oddPart d+4)%2^60)%2^60
def decode (d : Nat) := parse 20 (residue d)
def classify (d : Nat) := ((decode d).map Interval.test).getD false

theorem tuned (v : Word) (q : Nat) (live : 0<Shape.highs v)
    (e : (factor v*q+Queue.body v+4)%512=0) : gain q=factor v := by
  have h := head v q live e
  rw [gain,factor]
  unfold predicts at h
  simp only [h]

theorem agrees (q : Nat) (v : Word)
    (e : (gain q*q+Queue.body v+4)%2^60=0) : gain q=factor v := by
  cases v with
  | nil =>
    unfold gain factor at *
    simp only [List.headD_nil,Bool.false_eq_true,if_false,Queue.body] at *
    split <;> try rfl
    split at e <;> omega
  | cons b v =>
    unfold gain factor at *
    cases b <;> simp only [List.headD_cons,Bool.false_eq_true,if_false,if_true] <;>
      split <;> try rfl
    all_goals
      simp only [Queue.body,Bool.toNat_false,Bool.toNat_true] at e
      split at e <;> omega

theorem decoded_body (d : Nat) {v : Word} (h : Interval.terminal v) :
    decode d=some v ↔ Match d v := by
  have l : 0<Shape.highs v := by rw [h.2];decide
  constructor
  · intro p
    have f := (Interval.body_parse _ _ p).1
    unfold residue at f
    have a : (gain (oddPart d)*oddPart d+Queue.body v+4)%2^60=0 := by omega
    rw [agrees _ _ a] at a
    exact a
  intro p
  unfold Match at p
  have g := tuned v (oddPart d) l (by omega)
  have s : Queue.body v<2^60 := Nat.lt_of_lt_of_le (Queue.bounded v)
    (Nat.pow_le_pow_right (by decide) (by have := h.1;omega))
  have f : residue d=Queue.body v := by rw [residue,g];omega
  rw [decode,f,Interval.parse_body _ _ (Nat.le_of_lt h.1)]

theorem classified (d : Nat) : classify d=true ↔ hit d := by
  constructor
  · rw [classify]
    cases h : decode d with
    | none => intro e;contradiction
    | some v =>
      intro e
      have g : v.length<20 ∧ Shape.highs v=1 := of_decide_eq_true (show Interval.test v=true from e)
      exact ⟨v,g,(decoded_body d g).mp h⟩
  rintro ⟨v,h,m⟩
  rw [classify,(decoded_body d h).mpr m]
  exact decide_eq_true (show v.length<20 ∧ Shape.highs v=1 from h)

theorem long {p : CTS.Program} {w : Word} {k t : Nat}
    (live : ∀i,line p w i≠[]) (l : k+20≤t) (e : Nat) :
    decode (2^e*(strobes p w t-strobes p w k))=some ((line p w k).take 20) := by
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  have g := gap live (show k<t by omega) e
  have d : (factor (line p w k)*q+Queue.body (line p w k)+4)%2^60=0 := by
    unfold q
    rw [g]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _)
  have s := tuned (line p w k) q (positive live k) (by omega)
  have a : residue (2^e*(strobes p w t-strobes p w k))=Queue.body (line p w k)%2^60 := by
    rw [residue,s]
    unfold q at d
    omega
  rw [decode,a,Interval.body_take (line p w k) 20]
  exact Interval.parse_body _ _ (by rw [List.length_take];omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
