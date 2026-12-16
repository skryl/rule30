import Rule30.TrackBeaconSpacing
import Rule30.TrackBeaconVisit

/-! A single extra tap tests the exact size eight or ten at a
high. Its polarity is set by the common clock and the address.
The phase selects which size to test. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

theorem highCode (P v : Word) : code P (true::zeros v)=615570+2^21*code P v := by
  simp only [code,zeros,Bool.toNat_true,Bool.toNat_false]
  omega

def polarity (q : Clock) (k i : Nat) :=
  q.row (2^(3*k)*(bias q k+(615570+2^21*marker i))) (pin q k (7+i))

theorem highTap (q : Clock) (P v : Word) (k : Nat) {i : Nat} (g : i≤4) (l : i≤v.length) :
    q.row (age q k P (true::zeros v)) (pin q k (7+i))=
      (polarity q k i ^^ decide (i<v.length)) := by
  obtain ⟨d,h⟩ := atMarker P v i g l
  have e : age q k P (true::zeros v)=2^(3*k)*(bias q k+(615570+2^21*marker i))+
      2^(3*(k+(7+i))+1)*((decide (i<v.length)).toNat+2*d) := by
    rw [age,highCode,h,Nat.mul_add (2^21),←Nat.add_assoc,←Nat.add_assoc,
      Nat.mul_add,←Nat.mul_assoc _ _ ((decide _).toNat+_),←Nat.pow_add,
      ←Nat.mul_assoc _ _ ((decide _).toNat+_),←Nat.pow_add]
    rw [Nat.add_assoc (bias q k),show 3*k+(21+(3*i+1))=3*(k+(7+i))+1 by omega]
  have d' : decide (((decide (i<v.length)).toNat+2*d)%2=1)=decide (i<v.length) := by
    cases decide (i<v.length) <;> simp [Bool.toNat] <;> omega
  rw [e,pin,q.stride,d']
  rfl

inductive Stage | warning | closing | pulse
  deriving DecidableEq, Repr

namespace Stage

def phase : Stage → Nat
  | .warning => 2
  | .closing => 4
  | .pulse => 6

def index : Stage → Nat
  | .closing => 1
  | _ => 3

def check : Stage → Nat
  | .closing => 4
  | _ => 2

def lead : Stage → Nat
  | .warning => 30
  | .closing => 20
  | .pulse => 10

def tape (a : Stage) := true::zeros (List.replicate a.index false)

def fire (a : Stage) (q : Clock) (x : Row) (k : Nat) :=
  decide (k%8=a.phase) && x (pin q k a.check) && x (wire q k) &&
    (x (pin q k (7+a.index))==polarity q k a.index)

variable (a : Stage)

theorem small : a.check≤4 ∧ a.index≤4 := by cases a <;> decide

theorem bound {n k : Nat} (p : k%8=a.phase) (g : (k+n)%4=0) (b : 0<n) :
    a.check≤n ∧ (a.check<n → 5≤n) ∧ (7≤n → 7+a.index≤n) := by
  cases a <;> simp [phase,index,check] at * <;> omega

theorem literal (v : Word) (u : Spaced (true::zeros v)) (g : v.length=a.index) :
    true::zeros v=a.tape := by
  have s : Spaced v := u.2.2.2.2.2.2.2
  have z (w : Word) (h : Spaced w) (l : w.length≤4) :
      w=List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.length_cons] at l ⊢
      have d : b=false := by
        by_cases t : b=true
        · obtain ⟨u,rfl⟩ := h.1 t
          simp [zeros] at l
        exact Bool.eq_false_iff.mpr t
      rw [List.replicate_succ,d,←ih h.2 (by omega)]
  have e := z v s (by rw [g];exact a.small.2)
  rw [g] at e
  rw [e,tape]

end Stage
end Rule30.TrackBeacon
