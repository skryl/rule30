import Rule30.QueueDialDuskPath

/-! For arbitrary repetition count, two genuine Penta inputs lead to the same fully generated masked queue and opposite actual heads. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

namespace Trial
open Gauge.Trial (generated)
local notation "machine" => Penta.Binary.source

def copies (k : Nat) := 3*(k+1)
def command (k : Nat) := 10*copies k
def word (k : Nat) (m : Bool) := Gauge.Trial.raw (List.replicate (copies k) m)
def output (k : Nat) (m : Bool) := generated (List.replicate (copies k) m)

private theorem leading (u : Word) (m : Bool) :
    Gauge.Trial.raw (m::u)=Gauge.Trial.raw [m]++Gauge.Trial.raw u := by
  unfold Gauge.Trial.raw Penta.Binary.input Penta.Binary.encode
  rw [Gauge.Trial.digits,List.flatMap_append]
  cases m <;> rfl

private theorem blocks (l : Nat) (m : Bool) :
    hide m 0 (Gauge.Trial.raw (List.replicate l m))=Gauge.Trial.raw (List.replicate l false) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.replicate_succ,List.replicate_succ,leading,leading _ false]
    have g (u : Word) : hide m 0 (Gauge.Trial.raw [m]++u)=Gauge.Trial.raw [false]++hide m 0 u := by cases m <;> rfl
    rw [g,ih]

private theorem triples (l : Nat) (m : Bool) :
    veil m 0 (generated (List.replicate l m))=generated (List.replicate l false) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.replicate_succ,List.replicate_succ,generated,generated,List.flatMap_cons,
      List.flatMap_cons,←generated,←generated,append]
    have g : veil m 0 (Gauge.Trial.triple m)=Gauge.Trial.triple false := by cases m <;> rfl
    rw [g,rotate m _ (0+(Gauge.Trial.triple m).length) 0 (by cases m <;> decide),ih]

variable (P : Penta.Tape) (k : Nat) (m : Bool)

theorem size : (word k m).length=command k := by rw [word,Gauge.Trial.length,List.length_replicate];rfl

theorem first : mask (word k m)=m := by
  rw [word,show copies k=(copies k-1)+1 by unfold copies;omega,List.replicate_succ,leading]
  cases m <;> rfl

theorem equal : label (word k m)=word k false := by
  rw [label,first];exact blocks _ _

theorem produced : flow (machine P) (word k m) (command k)=output k m := by
  have h := Gauge.Trial.born P (List.replicate (copies k) m)
  rw [List.length_replicate] at h;exact h

theorem count : (output k m).length=3*copies k := by rw [output,Gauge.Trial.extent,List.length_replicate]

theorem head : ∃v,flow (machine P) (word k m) (command k)=m::v := by
  rw [produced,output,show copies k=(copies k-1)+1 by unfold copies;omega,List.replicate_succ]
  exact ⟨(!m)::false::generated (List.replicate (copies k-1) m),rfl⟩

theorem common :
    veil (mask (word k m)) (command k) (flow (machine P) (word k m) (command k))=output k false := by
  rw [first,produced,rotate m _ (command k) 0 (by unfold command copies;omega)]
  exact triples _ _

end Trial

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
