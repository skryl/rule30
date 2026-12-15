import Rule30.DoubleRelayCarry

/-!
A signed direction cell for the fourth command. On the branch where
B returned to zero, independently changing the direction bit at tick
192 and the gate output at tick 193 realizes increment, hold and
decrement on C. The two remaining trials bypass the return entirely.
-/
namespace Rule30.Double.Relay.Steer
open Rotor.Front.Pair.Compass
open Switch (Strip)

inductive Trial
  | selected (down gate : Bool)
  | bypass
  | two
  deriving DecidableEq, Repr

def Trial.bit : Trial → Bool
  | .two => true
  | _ => false

def Trial.level : Trial → Bool
  | .selected .. => false
  | _ => true

def Trial.down : Trial → Bool
  | .selected d _ => d
  | _ => false

def Trial.gate : Trial → Bool
  | .selected _ u => u
  | _ => true

def plain (a : Bool) := if a then Trial.two else .selected false true

def entry (t : Trial) := Carry.third t.bit t.level

def target (t : Trial) : State :=
  ⟨12,(entry t).b-1,(entry t).c+
    (if t.level || !t.gate then 0 else if t.down then -1 else 1)⟩

def input (a : Bool) := (Pair.input a <<< 128) ||| 0x9375f4b0c6ac674e204d6cf16ae5b669
def pre (w m : Nat) (t : Trial) :=
  power 64 (advance (m-64) (power 64 w) t.level)
def adjust (v m : Nat) (t : Trial) := if t.down then v ^^^ 2^(m+19) else v
def code (t : Trial) := adjust (pre (input t.bit) 256 t) 64 t
def last (t : Trial) := advance 64 (code t) t.gate

def point (x : Row) (d : Bool) := if d then Switch.flip x 19 else x
def pending (x : Row) (t : Trial) := point (Carry.routed x t.level) t.down
def output (x : Row) (t : Trial) := turn (pending x t) t.gate

variable {x : Row} {a : Bool} {w : Nat} {t : Trial}

theorem shifted (h : Strip x (-256) (input t.bit)) :
    Strip (Carry.routed x t.level) (-64) (pre (input t.bit) 256 t) :=
  strip_after (moved (m:=192) (strip_after h 64) t.level) 64

theorem pointed {m : Nat} (h : Strip x (-↑m) w) (u : Trial) :
    Strip (point x u.down) (-↑m) (adjust w m u) := by
  rw [point,adjust]
  split
  · simpa only [show -(m:Int)+↑(m+19:Nat)=19 by omega] using flipped h (m+19)
  exact h

theorem pending_strip (h : Strip x (-256) (input t.bit)) :
    Strip (pending x t) (-64) (code t) := pointed (m:=64) (shifted h) t

theorem output_strip (h : Strip x (-256) (input t.bit)) :
    Strip (output x t) 0 (last t) := moved (m:=64) (pending_strip h) _

set_option maxRecDepth 6000

private theorem check (t : Trial) :
    Carry.Good (pre (input t.bit) 256 t >>> 64) (entry t) ∧
    Carry.Good (code t >>> 64) (entry t) ∧ Carry.Good (last t) (target t) ∧
    (pre (input t.bit) 256 t).testBit 83=(t.level && !t.bit) ∧
    (code t).testBit 83=((t.level && !t.bit) || t.down) ∧ (H (code t)).testBit 72=true := by
  unfold Carry.Good Guard.Match
  cases t <;> decide +revert +kernel

theorem measure (h : Strip x (-256) (input t.bit)) :
    Carry.Reading (Carry.routed x t.level) (entry t) ∧
    Carry.Reading (pending x t) (entry t) ∧ Carry.Reading (output x t) (target t) ∧
    Carry.routed x t.level 19=(t.level && !t.bit) ∧ pending x t 19=((t.level && !t.bit) || t.down) ∧
    run (pending x t) 1 9=true := by
  have v := shifted h
  have u := pending_strip h
  obtain ⟨b,c,d,e,f,g⟩ := check t
  exact ⟨Carry.read (drop v 64) b,Carry.read (drop u 64) c,Carry.read (output_strip h) d,
    (v 83).trans e,(u 83).trans f,((strip_after u 1) 72).trans g⟩

/-- Both directions leave the current signed registers and next B
unchanged. The gate changes C by a signed unit only when enabled. -/
theorem directions (h : Strip x (-256) (input false)) (d u : Bool) :
    let y := Carry.routed x false
    let z := point y d
    let v := turn z u
    Carry.amountB y=0 ∧ Pair.amount y= -1 ∧ y 19=false ∧
    Carry.amountB z=0 ∧ Pair.amount z= -1 ∧ z 19=d ∧ run z 1 9=true ∧
    Carry.amountB v= -1 ∧ Pair.amount v= -1+(if u then (if z 19 then -1 else 1) else 0) := by
  obtain ⟨b,c,f,p,q,r⟩ := measure (t:=.selected d u) h
  change point (Carry.routed x false) d 19=d at q
  dsimp only
  rw [q]
  refine ⟨b.b,b.c,p,c.b,c.c,rfl,r,f.b,f.c.trans ?_⟩
  cases u <;> cases d <;> decide

/-- The direction and enable interventions are genuine single-site
flips on two successive rows. -/
theorem switch (h : Strip x (-256) (input false)) (d : Bool) :
    let z := point (Carry.routed x false) d
    output x (.selected d true)=run z 64 ∧
    output x (.selected d false)=run (Switch.flip (run z 1) 9) 63 := by
  let z := point (Carry.routed x false) d
  have p : run z 1 9=true := (measure (t:=.selected d false) h).2.2.2.2.2
  have q : Pulse.drive z false=Switch.flip (run z 1) 9 := by
    funext j
    by_cases k : j=9
    · subst j;rw [Switch.flip,if_pos rfl,p];rfl
    rw [Switch.flip,if_neg k,Pulse.drive,if_neg k];rfl
  exact ⟨by change turn z true=_;rw [← p,Relay.ordinary],congrArg (fun y => run y 63) q⟩

theorem ordinary (h : Strip x (-256) (input a)) :
    run x 1 9=true ∧ run x 65 9=a ∧ run x 128=Carry.latched x a ∧
    run x 192=Carry.routed x a ∧ run x 193 9=true ∧ run x 256=output x (plain a) := by
  have e : Strip x (-128) (Pair.input a) := by
    rw [show Pair.input a=input a >>> 128 by cases a <;> decide +kernel]
    exact drop h 128
  have g := Pair.control e true a
  have f := Relay.ordinary x
  rw [g.1] at f
  have b : run (run x 64) 1 9=a := by rw [← f,g.2.2.2.1];cases a <;> rfl
  have l : run x 128=Carry.latched x a := by
    rw [show 128=64+64 by decide,run_add,Carry.latched,← Relay.ordinary (run x 64),b]
  have m : run x 192=Carry.routed x a := by
    rw [show 192=128+64 by decide,run_add,l,Carry.routed]
  have u : run (Carry.routed x a) 1 9=true := by
    cases a
    · exact (measure (t:=.selected false true) h).2.2.2.2.2
    exact (measure (t:=.two) h).2.2.2.2.2
  refine ⟨g.1,?_,l,m,?_,?_⟩
  · rw [show 65=64+1 by decide,run_add,b]
  · rw [show 193=192+1 by decide,run_add,m,u]
  rw [show 256=192+64 by decide,run_add,m,← Relay.ordinary (Carry.routed x a),u]
  cases a <;> rfl

end Rule30.Double.Relay.Steer
