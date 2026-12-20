import Rule30.TrackSpoolDuoPathMarkResult

/-! Two successive decrements. The second physical sift is visible
in a fixed two-cell pattern. When both decrements are on the same
axis one raw site suffices. No decoded tape is fed into either test. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q code)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def value (q : Q) (a : Action) := a.hi q.lo && !q.hi

def probe (q : Q) (a : Action) (j : Nat) :=
  (cross (code q) (gate a)).2[j]?.getD false

theorem both (q : Q) (a : Action) :
    (probe q a 2 && !probe q a 75)=value q a := by
  rcases a with ⟨b,f⟩
  rcases q with ⟨l,k⟩
  have h : f=(fun x => if x then f true else f false) := funext (by intro x;cases x <;> rfl)
  rw [h]
  generalize f true=u
  generalize f false=v
  cases b <;> cases u <;> cases v <;> cases l <;> cases k <;> decide +kernel

theorem one (q : Q) (a : Action) (h : ∀b,a.hi b=(a.lo && !b)) :
    probe q a 56=value q a := by
  rcases a with ⟨b,f⟩
  rcases q with ⟨l,k⟩
  have e : f=(fun x => b && !x) := funext h
  rw [e]
  cases b <;> cases l <;> cases k <;> decide +kernel

def retain (d : Bool) (q : Bool) (a : Twin.Token) :=
  Twin.sift d (q ^^ Twin.hit d a) a

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)
    (h : Twin.mode (p q)=.prefix) (e : p (Pair.dest p q g)≠.halt)

def countGate (d k : Bool) (t : Twin.Token) : Action :=
  ⟨Twin.hit d t,fun b => Twin.hit k (retain d b t)⟩

include h e in
theorem counted (t : Twin.Token) (lead : Bool) :
    gateAt p q g (.cell lead (.token q t))=
      countGate (Twin.axis (p q)) (Twin.axis (p (Pair.dest p q g))) t := by
  have active : p q≠.halt := by intro k;rw [k] at h;contradiction
  have a (b : Bool) :=
    carried p e (tokenOutput p q g b lead t) false
  simp only [fragment,if_pos h,Twin.finishBit,Bool.false_xor] at a
  rw [gateAt,countGate]
  congr 1
  · simp [atom,carry,tokenEvent p active]
  exact funext a

theorem same (d : Bool) (t : Twin.Token) (b : Bool) :
    (countGate d d t).hi b=((countGate d d t).lo && !b) := Pair.retained d b t

theorem second (d k : Bool) (a : Q) (t : Twin.Token) :
    value a (countGate d k t)=Twin.hit k (retain k a.hi (retain d a.lo t)) :=
  (Pair.retained k a.hi _).symm

theorem toggled (d k : Bool) (a : Q) (t : Twin.Token) :
    value (Pair.changed a) (countGate d k t)=
      (value a (countGate d k t) ^^ Twin.hit k (retain d a.lo t)) := by
  simp only [value,Pair.changed,countGate]
  cases Twin.hit k (retain d a.lo t) <;> cases a.hi <;> rfl

end Rule30.TrackSpool.Duo.Twins.Path.Mark
