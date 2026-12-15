import Rule30.CompassBellShoreWall

/-!
Two adjacent lines of the west-going frame transmit a marked
signal. On every other legal Bell phase the data on the upper
line have been erased within two ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore
open Carrier (ray)
open Ruler (frame)

def Ready (x : Row) (s : Nat) := ∀ i<(↑(port s):Int), x i=wall i

def line (x : Row) (s t : Nat) := ray x t (port s)

def alarm (x : Row) (t : Nat) := run x t 2 ^^ run x t (-258)

variable {x : Row} {s t : Nat}

theorem Ready.before (r : Ready x s) (t : Nat) {i : Int} (lo : i<↑(port s)) :
    ray x t i=ray wall t i :=
  Carrier.Agree.after (i:=↑(port s)-1) (fun j h => r j (by omega)) t i (by omega)

theorem Ready.update (r : Ready x s) (t : Nat) :
    line x s (t+1)=localRule (ray wall t (↑(port s)-2))
      (ray wall t (↑(port s)-1)) (line x s t) := by
  rw [line,Carrier.advance,r.before _ (by omega),r.before _ (by omega)]
  rfl

theorem Ready.signed (r : Ready x s) (a : 13 ∣ s) (t : Nat) :
    (line x s t ^^ line wall s t)=x (port s) := by
  induction t with
  | zero => simp [line,ray,run,low a]
  | succ t ih =>
    have b : Ready wall s := fun _ _ => rfl
    rw [r.update,b.update,quiet a]
    have k : ∀ u v w : Bool,
        (localRule u false v ^^ localRule u false w)=(v ^^ w) := by decide
    rw [k,ih]

theorem Ready.same (r : Ready x s) (h : legal s) (a : ¬13 ∣ s) (le : 2≤t) :
    line x s t=line wall s t := by
  have b : Ready wall s := fun _ _ => rfl
  have gone : line x s 2=line wall s 2 := by
    rw [r.update,b.update]
    rcases erased h a with e|e
    · rw [r.update,b.update,e,localRule,localRule,localRule,localRule]
      simp
    rw [e,localRule,localRule]
    simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact gone
  | succ k ih => rw [←Nat.add_assoc,r.update,b.update,ih (by omega)]

theorem Ready.value (r : Ready x s) (h : legal s) (le : 2≤t) (e : t%5=1) :
    line x s t= (decide (13 ∣ s) && !x (port s)) := by
  have ref : line wall s t=decide (13 ∣ s) := reference h e
  by_cases a : 13 ∣ s
  · have k := r.signed a t
    rw [ref,decide_eq_true a] at k
    rw [decide_eq_true a]
    cases r' : line x s t <;> rw [r'] at k <;> rw [←k] <;> rfl
  rw [r.same h a le,ref,decide_eq_false a,Bool.false_and]

/-- The two sites agree at every earlier tick, including off-clock ticks. -/
theorem Ready.silent (r : Ready x s) (lt : t<due s) : alarm x t=false := by
  have e (i : Int) (hi : i≤2) : run x t i=run wall t i :=
    light_cone fun j _ k => r j (by unfold port;unfold due at lt;omega)
  have f : run wall t 2=run wall t (-258) := by
    rw [lab,lab]
    exact repeat_at (by omega)
  rw [alarm,e 2 (by decide), e (-258) (by decide),f,Bool.xor_self]

theorem Ready.received (r : Ready x s) (h : legal s) :
    run x (due s) 2=(decide (13 ∣ s) && !x (port s)) := by
  have e := r.value (t:=due s) h (by unfold due;omega) (by unfold due age;omega)
  rwa [line,ray,show (↑(port s):Int)-↑(due s)=2 by unfold port due;omega] at e

theorem Ready.flash (r : Ready x s) (h : legal s) :
    alarm x (due s)=(decide (13 ∣ s) && x (port s)) := by
  have e : run x (due s) (-258)=run wall (due s) (-258) :=
    light_cone fun j _ k => r j (by unfold port; unfold due at k;omega)
  have v : run wall (due s) 2=decide (13 ∣ s) := by
    have q := reference (t:=due s) h (by unfold due age;omega)
    rwa [ray,show (↑(port s):Int)-↑(due s)=2 by unfold port due;omega] at q
  have eq : run wall (due s) (-258)=run wall (due s) 2 := by
    rw [lab,lab]
    exact repeat_at (by omega)
  rw [alarm,r.received h,e,eq,v]
  cases decide (13 ∣ s) <;> cases x (port s) <;> rfl

/-- The launch output at moving ray 226 is the bit that arrives at site 2. -/
theorem Ready.gate (r : Ready x s) (h : legal s) (p : 0<s) :
    frame x (age s+1) 226=run x (due s) 2 := by
  have e := r.value (t:=age s+1) h (by unfold age;omega) (by unfold age;omega)
  rw [frame,r.received h,←e,line,ray]
  congr 1
  unfold port
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
