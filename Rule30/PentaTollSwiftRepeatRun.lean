import Rule30.PentaTollSwiftRepeatWatch
import Rule30.PentaTollSwiftRepeat
import Rule30.PentaTollSwiftSender

/-! One stationary assignment. The origin is never translated.
At the end of an open slot only, assign at site 220 the OR of a
preload sample and one of the actual earlier lamp samples. Hold
each sample three slots. The west program suppresses duplicates. -/
namespace Rule30.Penta.Toll.Swift.Port
open Chart (Pair)
open Nine (Code)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev Stream := Nat → Row

def lamps (f : Stream) (k : Nat) := run (f (k/3)) (offset (k%3)) (-1)
def raw (v : Nat → Bool) (d : Nat) (f : Stream) (j : Nat) :=
  v j || Code.hold d (lamps f) j

def listen (p : Program) (v : Nat → Bool) (d : Nat) (f : Stream) : Nat → Bool
  | 0 => false
  | j+1 => (p j).admit && raw v d f (j+1)

def play (p : Program) (d : Nat) (hd : 0<d) (x : Row) (v : Nat → Bool) : Nat → Row
  | 0 => x
  | j+1 =>
    let echo := if j+1<d then false else
      let k := (j+1-d)/3
      run (play p d hd x v (k/3)) (offset (k%3)) (-1)
    next (play p d hd x v j) (p j) (v (j+1) || echo)
termination_by j => j
decreasing_by all_goals omega

structure Runs (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) : Prop where
  fits : Fits (f 0) p
  step : ∀j,f (j+1)=next (f j) (p j) (raw v d f (j+1))

variable {p : Program} {d : Nat} {v : Nat → Bool} {f : Stream} {x : Row}

theorem actual (hd : 0<d) (a : Fits x p) (v : Nat → Bool) :
    Runs p d v (play p d hd x v) := by
  constructor
  · rw [play];exact a
  intro j
  rw [play,raw,Code.hold]
  rfl

def state (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) (j : Nat) : Pair :=
  (carry p (listen p v d f) j,listen p v d f j)

theorem Runs.live (h : Runs p d v f) (j : Nat) :
    Ready (f j) p j (state p d v f j) := by
  induction j with
  | zero => exact h.fits
  | succ j ih =>
    rw [h.step]
    exact Port.step (c:=p j) (a:=state p d v f j) (y:=supply p (j+1)) ih.installed _

theorem Runs.output (h : Runs p d v f) (j : Nat) :
    [lamps f (3*j),lamps f (3*j+1),lamps f (3*j+2)]=(p j).act.bits (state p d v f j) := by
  have a := (Rule.effect (c:=p j) (p:=state p d v f j)
    (y:=supply p (j+1)) (h.live j).installed).output
  simp only [lamps,show 3*j/3=j by omega,show 3*j%3=0 by omega,show (3*j+1)/3=j by omega,
    show (3*j+1)%3=1 by omega,show (3*j+2)/3=j by omega,show (3*j+2)%3=2 by omega]
  exact a

theorem Runs.active (h : Runs p d v f) (k : Nat) :
    lamps f k=true → listen p v d f (k/3)=true := by
  intro l
  have b := h.output (k/3)
  cases e : listen p v d f (k/3) with
  | true => rfl
  | false =>
    have a (m : Kind) (q : Bool) : m.bits (q,false)=[false,false,false] := by
      cases m <;> cases q <;> decide
    rw [state,e,a] at b
    simp only [List.cons.injEq,and_true] at b
    rcases (show k=3*(k/3) ∨ k=3*(k/3)+1 ∨ k=3*(k/3)+2 by omega) with r|r|r
    · rw [r,b.1] at l;contradiction
    · rw [r,b.2.1] at l;contradiction
    rw [r,b.2.2] at l;contradiction

def film (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) (t : Nat) :=
  let j := t/length
  slot (f j) (p j) (raw v d f (j+1)) (t%length)

def report (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) (j : Nat) :=
  hit (p j) (state p d v f j)

theorem Runs.fires (h : Runs p d v f) (t : Nat) :
    plate.fires (film p d v f t) ↔ ∃j,t=length*j+11235 ∧ report p d v f j=true := by
  rw [film,spatial (h.live _) _ _ (Nat.mod_lt _ (by decide))]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨t/length,by unfold length at *;omega,b⟩
  rintro ⟨j,e,b⟩
  rw [show t/length=j by unfold length at *;omega,show t%length=11235 by unfold length at *;omega]
  exact ⟨rfl,b⟩

end Rule30.Penta.Toll.Swift.Port
