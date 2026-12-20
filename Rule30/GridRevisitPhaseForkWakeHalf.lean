import Rule30.GridRevisitPhaseForkWakeHalfCheck

/-!
The first departure of the 68-clock carries the low delay digit
and the wake bit gated by that digit. Its time retains the entire
remaining quotient. The input is a low pulse with a restricted wake,
not a claim about every possible continuation of a low pulse.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Relay (put)
open LampStop.Octave.Half.Band (Flight)
set_option exponentiation.threshold 400

def time (k : Nat) := 229+68*(k/2)
def parity (k : Nat) := decide (k%2=1)
def Front (x : Row) (j : Int) (t : Nat) (odd u : Bool) :=
  Flight clock x j t 17 (code odd u)
def Full (x : Row) (j : Int) (t : Nat) (odd d u : Bool) :=
  Flight clock x j t (size odd d u) (detail odd d u)
def Input (x : Row) (j : Int) (k : Nat) (d : Bool) :=
  Fetch.Idle x j 18 (34*k) ∧ Strip (frame x (34*k)) j (room d) (head d)
def Armed (x : Row) (j : Int) (odd d : Bool) :=
  Strip x (j-269) 269 (layer (start odd)) ∧ Strip x j (room d) (head d)

variable {x : Row} {j : Int} {k t : Nat} {odd d u : Bool}

theorem stable (i : Nat) :
    layer i<2^269 ∧ eff (layer i)=clock i ∧
    ∀q : Fin 4,eff q.val=drive i →
      tick (2^269*q.val+layer i)%2^269=layer (i+1) := by
  have z := checked ⟨i%68,by omega⟩
  dsimp only [layer,clock,drive,pair] at z ⊢
  rw [Nat.mod_mod,show (18+i%68)%34=(18+i)%34 by omega,
    show (i%68+1)%68=(i+1)%68 by omega] at z
  exact z

theorem Full.front (h : Full x j t odd d u) : Front x j t odd u :=
  ⟨h.1,h.2.trim (low_bits odd d u).1 (low_bits odd d u).2⟩

theorem Front.raw (h : Front x j t odd u) :
    frame x t (j+5)=odd ∧ frame x t (j+16)=(u && !odd) := by
  exact ⟨(h.2 5 (by decide)).trans (by cases odd <;> cases u <;> decide),
    (h.2 16 (by decide)).trans (by cases odd <;> cases u <;> decide)⟩

theorem Front.departed (h : Front x j (time k) odd u) :
    ¬LampStop.Octave.Half.Band.Pair clock (frame x (time k)) j (time k) := by
  intro e
  obtain ⟨q,z,y⟩ := LampStop.Octave.Half.Band.Pair.small e
  have g := z 0 (by decide)
  rw [h.2 0 (by decide)] at g
  rw [clock,show time k%68=229%68 by unfold time;omega] at y
  have a : ∀r : Fin 4,eff r.val=clock 229 → r.val.testBit 0=false := by decide
  have v : (code odd u).testBit 0=true := by cases odd <;> cases u <;> decide
  rw [v,a q y] at g
  contradiction

theorem phase (k : Nat) :
    start (parity k)=34*(k%2) ∧ layer (34*k)=layer (start (parity k)) ∧
    34*k+(229-start (parity k))=time k := by
  have e : start (parity k)=34*(k%2) := by
    rw [parity,start]
    by_cases r : k%2=1
    · rw [decide_eq_true r,r];rfl
    rw [decide_eq_false r,show k%2=0 by omega];rfl
  rw [e,layer,layer,show 34*k%68=34*(k%2)%68 by omega]
  exact ⟨rfl,rfl,by unfold time;omega⟩

theorem Input.low (h : Input x j k d) : Fetch.Signal x j 18 (34*k) true := by
  have a := h.2.trim (Nat.le_of_lt (entrance d).1) (entrance d).2.2.1
  exact ⟨h.1,a.trim (by decide) (by decide),by change (18+(34*k+0))%34=18;omega⟩

theorem Input.arm (h : Input x j k d) (z : Strip x (j-269) 269 plate) :
    Armed (frame x (34*k)) j (parity k) d ∧
    LampStop.Octave.Half.Band.Idle clock x (j-269) (34*k) := by
  have a : LampStop.Octave.Half.Band.Idle drive x j (34*k) := h.1
  obtain ⟨w,v⟩ := LampStop.Octave.Half.Band.idle (by decide) stable z a
  rw [(phase k).2.1] at w
  exact ⟨⟨w,h.2⟩,v⟩

theorem Armed.raw (h : Armed x j odd d) :
    Strip x j 33 0x1e92b8c32 ∧ x (j+33)=d :=
  ⟨h.2.trim (Nat.le_of_lt (entrance d).1) (entrance d).2.2.1,
    (h.2 33 (entrance d).1).trans (entrance d).2.1⟩

theorem Armed.join (h : Armed x j odd d) (b : Bool) :
    Strip (put x (j+33) b) (j-269) (269+room d)
      (2^269*alter d b+layer (start odd)) := by
  have w : Strip (put x (j+33) b) (j-269) 269 (layer (start odd)) := by
    intro i l
    rw [put,if_neg (by omega)]
    exact h.1 i l
  exact Pace.join w (Cascade.edit h.2 33 b) (stable _).1

private theorem shifted (e t v n : Nat) :
    LampStop.Octave.Half.Band.Clear (fun i => clock (e+i)) n t v=
    LampStop.Octave.Half.Band.Clear clock n (e+t) v := by
  induction n generalizing t v with
  | zero => rfl
  | succ n ih =>
    rw [LampStop.Octave.Half.Band.Clear,LampStop.Octave.Half.Band.Clear,ih,Nat.add_assoc]

theorem Armed.write (h : Armed x j odd d) (b : Bool) :
    Flight (fun t => clock (start odd+t)) (put x (j+33) b) (j-269)
      (229-start odd) (size odd d b) (detail odd d b) := by
  have e : LampStop.Octave.Half.Band.Valid (fun t => clock (start odd+t))
      0 (229-start odd) (269+room d) (2^269*alter d b+layer (start odd))
      (size odd d b) (detail odd d b) (cert odd d b)=true := by
    rw [LampStop.Octave.Half.Band.Valid,shifted,Nat.add_zero]
    exact verified odd d b
  have w : Strip (frame (put x (j+33) b) 0) (j-269) (269+room d)
      (2^269*alter d b+layer (start odd)) := by rw [Ruler.origin];exact h.join b
  have v := LampStop.Octave.Half.Band.flight
    (fun _ l => by omega) w e (fun _ => rfl)
  rwa [Nat.zero_add] at v

theorem transfer (w : Strip x (j-269) 269 plate) (a : Input x j k d) :
    Full x (j-269) (time k) (parity k) d d := by
  obtain ⟨h,r⟩ := a.arm w
  have e : put (frame x (34*k)) (j+33) d=frame x (34*k) := by
    funext i
    rw [put]
    split
    · subst i;exact h.raw.2.symm
    rfl
  have g := h.join d
  rw [e] at g
  rw [←(phase k).2.2]
  exact LampStop.Octave.Half.Band.flight r g (verified _ _ _) (fun i => by
    rw [clock,clock,(phase k).1,show (34*(k%2)+i)%68=(34*k+i)%68 by omega])

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
