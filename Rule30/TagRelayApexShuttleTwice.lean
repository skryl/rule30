import Rule30.TagRelayApexShuttleTen

/-! Two generated contacts on the finite installation. The low
control writes two residues behind the surviving X. The newly
written 2 then reaches the head and chooses the next tail digit. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
open Rotor.Front.Pair.Compass.DoubleTape
open Serial (Edits)
set_option Elab.async false
set_option maxRecDepth 500

def secondRow (x : Row) (rescue : Bool) := if rescue then high x else contact x

variable {x : Row} {b : Bool}

theorem Ten.launch (h : Ten x (initial b)) : run x 440031 42512=b := by
  have g := h.generated Serial.quiet (k:=0) (by decide)
  rw [Retry.sent,Serial.read,Serial.frame,Shuttle.state] at g
  rw [g]
  cases b <;> rfl

theorem Ten.first_edit (h : Ten x (initial b)) (j : Int) :
    low x j≠run x 440031 j ↔ b=true ∧ j=42512 := by
  by_cases a : j=42512
  · subst j
    simp [low,replace,h.launch]
  simp [low,replace,a]

theorem Ten.first_row (h : Ten x (initial b)) (r : Bool) :
    Serial.frame x (controls b r) 1=run (low x) 101928 := by
  rw [Serial.frame,Serial.frame,Serial.applyAt,Serial.read,h.launch]
  cases b <;> rfl

theorem Ten.second_row (h : Ten x (initial b)) (r : Bool) :
    Serial.frame x (controls b r) 2=run (low x) 643887 := by
  rw [Serial.frame,h.first_row,show controls b r 1=none by simp [controls],Serial.untouched,
    ←run_add,←run_add]

theorem Ten.first_writes (h : Ten x (initial b)) :
    fifo 1 (Spool.read (run (low x) 101928))=⟨0,[1,2,3]⟩ ∧
    fifo 2 (Spool.read (run (low x) 643887))=⟨0,[2,3,2]⟩ := by
  have p := h.read (controls b false) (k:=1) (by decide)
  have q := h.read (controls b false) (k:=2) (by decide)
  rw [inspect,h.first_row] at p
  rw [inspect,h.second_row] at q
  exact ⟨p.trans (Shuttle.first b false).2.1,q.trans (Shuttle.first b false).2.2.1⟩

theorem Ten.emitted (h : Ten x (initial b)) : contact x 42512=false := by
  have g := h.generated (controls b false) (k:=2) (by decide)
  rw [Retry.sent,Serial.read,h.second_row,←run_add] at g
  exact g.trans ((by decide +kernel : ∀u : Bool,
    sense (Shuttle.state (initial u) (controls u false) 2)=false) b)

theorem Ten.one (h : Ten x (initial b)) (j : Int) :
    high x j≠contact x j ↔ j=42512 := by
  by_cases a : j=42512
  · subst j
    simp [high,replace,h.emitted]
  simp [high,replace,a]

theorem Ten.next_frame (h : Ten x (initial b)) (r : Bool) :
    Serial.frame x (controls b r) 3=run (secondRow x r) 101928 := by
  rw [Serial.frame,h.second_row]
  cases r with
  | false =>
    rw [show controls b false 2=none by simp [controls],Serial.untouched,
      ←run_add (low x) 643887 440031,secondRow,if_neg (by decide),contact]
  | true =>
    rw [show controls b true 2=some true by simp [controls],Serial.applyAt,write,←run_add,
      secondRow,if_pos rfl,high,contact,Option.getD_some]

theorem Ten.next_write (h : Ten x (initial b)) (r : Bool) :
    fifo 3 (Spool.read (run (secondRow x r) 101928))=splitQueue r := by
  have p := h.read (controls b r) (k:=3) (by decide)
  rw [inspect,h.next_frame] at p
  exact p.trans (Shuttle.first b r).2.2.2

theorem Ten.rest (h : Ten x (initial b)) (r : Bool) (k : Nat) :
    Serial.frame x (controls b r) (3+k)=run (secondRow x r) (101928+541959*k) := by
  induction k with
  | zero => exact h.next_frame r
  | succ k ih =>
    rw [←Nat.add_assoc,Serial.frame,ih,show controls b r (3+k)=none by
      simp [controls,show 3+k≠2 by omega],Serial.untouched,←run_add,←run_add]
    exact congrArg (run (secondRow x r)) (by omega)

theorem Ten.completion (h : Ten x (initial b)) (r : Bool) :
    Remote.Terminal (secondRow x r) 4437600 r := by
  have a : used 1 (Shuttle.state (initial b) (controls b r) 10)=true :=
    valid (admitted b) (legal b r) 10
  have d : Terminal.hit goal (Shuttle.state (initial b) (controls b r) 10)=true ↔ r=false := by
    rw [selection _ a,empty_iff _ _ a]
    exact (exhausted b r 10).trans (and_iff_left (Nat.le_refl _))
  have e : (!(Terminal.hit goal (Shuttle.state (initial b) (controls b r) 10)))=r := by
    exact (by decide : ∀a c : Bool,(a=true ↔ c=false) → (!a)=c) _ _ d
  have t := h.project (controls b r)
  rw [e,show (10:Nat)=3+7 from rfl,h.rest] at t
  have q (y : Row) (m n : Nat) (u : Bool) (g : Remote.Terminal (run y m) n u) :
      Remote.Terminal y (m+n) u :=
    ⟨by rw [run_add];exact g.loaded,by rw [run_add];exact g.flag,by rw [run_add];exact g.high⟩
  exact q _ _ _ _ t

end Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
