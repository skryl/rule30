import Rule30.LampStopCarrier29RimQuarterDuetBridgeGate

/-! The live high operand selects a fresh assignment before the pending rounds
have to finish. Eight copies of the bank put the result back in countdown form. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (Machine West)
abbrev Bank := List Pair.Twist.Command

/-- Count r starts as 16r. Every subsequent assignment uses 16r+1. -/
def code (d : Bool) (r : Nat) := 16*r+(!d).toNat
def expand (a : Bank) := (List.replicate 8 a).flatten
def place (d : Bool) (a : Bank) (s : RingScan.Tape) :=
  mount d (Sensor.install false d 0 (receiver (Return.body (expand a) s)))
def span (a : Bank) := 10841+31344*a.length
def cost (a : Bank) := 780+22712*a.length
def elapsed (d : Bool) (a : Bank) := moment d 0+cost a

theorem coding (d : Bool) (r : Nat) :
    lag d (code d r)=4*r ∧ lowBit d (code d r)=true ∧
    odd (code d r)=(!d) ∧ Sensor.running d (code d r) 0=decide (0<r) := by
  have a : lag d (code d r)=4*r ∧ lowBit d (code d r)=true ∧ odd (code d r)=(!d) := by
    have e : (16*r+1)/2%2=0 := by omega
    cases d <;> simp [lag,lowBit,code,halfUp,odd,e] <;> omega
  refine ⟨a.1,a.2.1,a.2.2,?_⟩
  rw [Sensor.running,a.1,decide_eq_decide]
  omega

theorem width (a : Bank) : (expand a).length=8*a.length := by
  have f (i : Nat) : (List.replicate i a).flatten.length=i*a.length := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,
        Nat.succ_mul,Nat.add_comm]
  exact f 8

theorem scaled (a : Bank) (b : Bool) :
    Return.code (Return.tally b (expand a))=code false (Return.tally b a) := by
  have f (i : Nat) : Return.tally b (List.replicate i a).flatten=i*Return.tally b a := by
    induction i with
    | zero => simp [Return.tally,Pair.Twist.Sense.result]
    | succ i ih =>
      unfold Return.tally Pair.Twist.Sense.result at ih ⊢
      rw [List.replicate_succ,List.flatten_cons,List.map_append,List.count_append,ih,
        Nat.succ_mul,Nat.add_comm]
  rw [Return.code,expand,f,code]
  simp
  omega

variable {x : Row} {n k r : Nat} {d : Bool} {a : Bank} {s : RingScan.Tape}

/-- Phase one never exposes A at round zero. In phase zero we use
strictly positive codes, including the code 1 for count zero. -/
theorem usable (l : d=true ∨ 0<k) (e : lag d k=4*0) : lowBit d k=true := by
  have h := sum d k
  rw [e,halfUp] at h
  cases u : lowBit d k
  · rw [u] at h
    cases d <;> simp at l h <;> omega
  rfl

def probe (x : Row) (n : Nat) (d edit : Bool) :=
  change (frame x (moment d 0)) (n+9717) edit

theorem sign (h : Machine x n k (place d a s)) (l : d=true ∨ 0<k) :
    frame x (moment d 0) (-↑(n+9727:Nat))=Sensor.running d k 0 ∧
    ∀edit, let z := frame (probe x n d edit) 148
           Pair.Signal z (n+9927) 0 0 (some (Sensor.running d k 0 ^^ edit)) ∧
           West z (n+9927)=Return.body (expand a) s := by
  obtain ⟨_,u,w⟩ := attached
    (s:=Sensor.install false d 0 (receiver (Return.body (expand a) s))) h
  exact transfer (by omega) u w (by omega) (usable l)

theorem selected (h : Machine x n k (place d a s)) (l : d=true ∨ 0<k)
    (edit : Bool) :
    Machine (frame (probe x n d edit) (cost a)) (n+span a)
      (code false (Return.tally (Sensor.running d k 0 ^^ edit) a)) s := by
  obtain ⟨g,w⟩ := (sign h l).2 edit
  have y := Return.runBank (by omega) g w
  rw [scaled,width,←Ruler.add,show 148+(632+2839*(8*a.length))=cost a by unfold cost;omega,
    show n+9927+(914+3918*(8*a.length))=n+span a by unfold span;omega] at y
  exact y

/-- The unedited orbit delivers the selected count with any suffix intact. -/
theorem deliver (h : Machine x n k (place d a s)) (l : d=true ∨ 0<k) :
    Machine (frame x (elapsed d a)) (n+span a)
      (code false (Return.tally (Sensor.running d k 0) a)) s := by
  have g := selected h l false
  rw [Bool.xor_false] at g
  rw [elapsed,Ruler.add]
  exact g

theorem valid (d : Bool) (r : Nat) : d=true ∨ 0<code d r := by
  cases d <;> simp [code]

theorem countdown (h : Machine x n (code d r) (place d a s)) :
    Cue (frame x (base d)) (n+9717) r (!d) true (Sensor.state false) := by
  obtain ⟨_,u,w⟩ := attached
    (s:=Sensor.install false d 0 (receiver (Return.body (expand a) s))) h
  obtain ⟨l,e,b,_⟩ := coding d r
  have g := cue u (Sensor.prepared u (by omega) w).1 l
  rw [e,b] at g
  exact g

/-- Both registers use the same physical trajectory. The old one still
executes r rounds and its terminal command. The new one is available at a
time fixed before either tally is known. -/
theorem preserve (h : Machine x n (code d r) (place d a s)) :
    Cue (frame x (base d)) (n+9717) r (!d) true (Sensor.state false) ∧
    frame x (moment d 0) (-↑(n+9727:Nat))=decide (0<r) ∧
    Machine (frame x (elapsed d a)) (n+span a) (code false (Return.update a r)) s := by
  have q := coding d r
  refine ⟨countdown h,(sign h (valid d r)).1.trans q.2.2.2,?_⟩
  have g := deliver h (valid d r)
  rw [q.2.2.2] at g
  exact g

/-- Invert one operand and the assignment takes the other bank. -/
theorem diagnostic (h : Machine x n (code d r) (place d a s)) :
    Machine (frame (probe x n d true) (cost a)) (n+span a)
      (code false (Return.tally (!decide (0<r)) a)) s := by
  have g := selected h (valid d r) true
  rw [(coding d r).2.2.2,Bool.xor_true] at g
  exact g

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
