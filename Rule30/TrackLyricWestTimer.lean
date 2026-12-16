import Rule30.TrackLyricWestPair

/-! Real-time machine with a single natural register. Its value is the
exponent of the next sample. The two low bits select the photo and
remember the last B bit. The next bit distinguishes survey from live
execution. Appointments advance by arithmetic on this value and the
current raw observation. The initial register is independent of input. -/
namespace Rule30.TrackLyric.West.Slots
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1000

def appointment (p : CTS.Program) (E : Nat) :=
  period p*(lag (label p (E/8)) (E%8)+2^E)
def due (p : CTS.Program) (E t : Nat) : Bool :=
  decide (E≤epoch p t) && decide (appointment p E=t)
def alarm (E : Nat) (b : Bool) := decide (E%8=5) && b

def reopen (p : CTS.Program) (q : Nat) :=
  1+8^(Digits.first q)*Queue.body (Queue.production p (3*0) true)
def increment (p : CTS.Program) (q : Nat) (live a : Bool) :=
  let k := Digits.first q
  let s := q+Queue.skip (3*k) a
  if live then s+8^(Empty.width q)*Queue.body (Queue.production p (3*k) a) else s

def turn (p : CTS.Program) (E : Nat) (b : Bool) :=
  let q := label p (E/8)
  let live := decide (4≤E%8)
  if E%4=0 then E+1+b.toNat
  else if E%4=2 then exponent p (increment p q live b) 0 (stage live)
  else if b then exponent p (reopen p q) 0 (stage true) else E+7

def update (p : CTS.Program) (E t : Nat) (b : Bool) :=
  if due p E t && !(alarm E b) then turn p E b else E
def register (p : CTS.Program) (f : Nat → Bool) : Nat → Nat
  | 0 => exponent p 0 0 (stage false)
  | t+1 => update p (register p f t) t (f t)
def rings (p : CTS.Program) (f : Nat → Bool) (t : Nat) :=
  due p (register p f t) t=true ∧ alarm (register p f t) (f t)=true
def reach (p : CTS.Program) (f : Nat → Bool) (E : Nat) :=
  register p f (appointment p E)=E

variable {p : CTS.Program} {f : Nat → Bool} {q i d E F t s : Nat}

theorem test : due p E t=true ↔ appointment p E=t := by
  simp only [due,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [←h,epoch,appointment,Nat.mul_div_cancel_left _ (positive p)]
  have := Nat.two_pow_pos E
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_add_left _ _)

theorem atDate (a : i<span p q) (b : d<8) :
    appointment p (exponent p q i d)=date p q i d := by
  have h : exponent p q i d/8=slot p q i := by unfold exponent;omega
  have j : exponent p q i d%8=d := by unfold exponent;omega
  rw [appointment,h,j,inverse a];rfl

theorem still (r : register p f s=E) (a : s≤t) (b : t≤appointment p E) :
    register p f t=E := by
  induction a with
  | refl => exact r
  | step d ih =>
    rw [register,update,ih (by omega)]
    apply if_neg
    intro v
    have := test.mp (Bool.and_eq_true _ _ |>.mp v).1
    omega

theorem first (p : CTS.Program) (f : Nat → Bool) :
    reach p f (exponent p 0 0 (stage false)) :=
  still (s:=0) rfl (Nat.zero_le _) (Nat.le_refl _)

theorem jump (r : reach p f E) (q : alarm E (f (appointment p E))=false)
    (v : turn p E (f (appointment p E))=F) (a : appointment p E<appointment p F) :
    reach p f F := by
  apply still (s:=appointment p E+1) _ a (Nat.le_refl _)
  rw [register,update,show register p f (appointment p E)=E from r,
    test.mpr rfl,q]
  exact v

theorem lock (r : rings p f s) (a : s≤t) : register p f t=register p f s := by
  induction a with
  | refl => rfl
  | @step n d ih =>
    rw [register,update,ih]
    apply if_neg
    intro v
    have h := (Bool.and_eq_true _ _).mp v
    obtain rfl : n=s := (test.mp h.1).symm.trans (test.mp r.1)
    rw [r.2] at h
    simp at h

theorem before (r : reach p f E) (h : rings p f t) : appointment p E≤t := by
  apply Nat.le_of_not_gt
  intro g
  have c := lock h (Nat.le_of_lt g)
  rw [show register p f (appointment p E)=E from r] at c
  have y := test.mp h.1
  rw [←c] at y
  omega

theorem single (r : rings p f s) (h : rings p f t) : s=t := by
  have y := lock r (Nat.le_max_left s t)
  have z := lock h (Nat.le_max_right s t)
  have a := test.mp r.1
  rw [←y,z] at a
  exact a.symm.trans (test.mp h.1)

theorem physical (r : rings p f s) : (register p f s)%8=5 ∧ f s=true := by
  have := r.2
  simpa only [alarm,Bool.and_eq_true,decide_eq_true_eq] using this

end Rule30.TrackLyric.West.Slots
