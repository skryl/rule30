import Rule30.TagRelayApexLampLive

/-! Change only the last tag append decision on the nonhalting
011 cycle. The same detector watches the entire history, including
everything before that intervention and every later Rule 30 tick. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Live
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Retry.Live (commands edit)
set_option Elab.async false

def cut (x : Row) (t : Nat) : Row :=
  if t<103892 then run x t else run (edit x) (t-103892)

theorem single (x : Row) (j : Int) :
    cut x 103892 j≠run x 103892 j ↔ j=168 := by
  rw [cut,if_neg (by decide),Nat.sub_self,run]
  exact Retry.Live.single x j

theorem resume (x : Row) (t : Nat) : cut x (103892+t)=run (edit x) t := by
  rw [cut,if_neg (by omega),Nat.add_sub_cancel_left]

variable {x : Row}

theorem gate (g : Ready x west 3) :
    run x 103892 168=false ∧ Ready (run (edit x) 17080) control 11 := by
  have v : commands 6=commands 5++[Tag.program 5] := rfl
  rw [west,v,Sequence.lay_append] at g
  have h := Sequence.send (cs:=commands 5) (y:=Sequence.lay [Tag.program 5] mask) g
  rw [size,eval,show Tag.position 3 5=Tag.Latch.input true by decide +kernel] at h
  have z := Tag.Latch.gate (b:=true) (y:=mask) h
  have y := (Apex.command 0).send (y:=control) z.2.2
  have q := z.1
  rw [←run_add] at q
  rw [←run_add,←run_add,show (Apex.command 0).state (Tag.Latch.label (!true))=11 by decide +kernel] at y
  exact ⟨q,y⟩

theorem enabled (g : Ready x west 3) : Prepared (run (edit x) 558758) true := by
  have h := Bridge.update select (y:=tape 0) (gate g).2
  rw [←run_add] at h
  exact h

theorem modified (g : Ready x west 3) (dense : Bool) (t : Nat) :
    test (cut x) dense t ↔ ∃k,t=5542390+2709795*k := by
  have a (j : Nat) (_ : j<541678) :
      cut x (120972+j)=run (run (edit x) 17080) j := by
    rw [show 120972+j=103892+(17080+j) by omega,resume,run_add]
  have q (j : Nat) : cut x (662650+j)=trace (run (edit x) 558758) Serial.quiet j := by
    rw [show 662650+j=103892+(558758+j) by omega,resume,run_add,raw]
  rw [listen (gate g).2 (by decide) a (enabled g) q]
  apply exists_congr
  intro k
  have f : Retry.fired true Serial.quiet=true := rfl
  have key : Retry.delivered (run (edit x) 558758) Serial.quiet=
      Retry.sent (run (edit x) 558758) Serial.quiet := by
    rw [get (enabled g),emit (enabled g)]
    rfl
  rw [key,train (enabled g),f,if_pos rfl,formula]
  simp

theorem switches (g : Ready x west 3) (dense : Bool) (t : Nat) :
    ¬Beacon.Long.test Beacon.Long.count dense x t ∧
    (test (cut x) dense t ↔ ∃k,t=5542390+2709795*k) := by
  rw [all_ticks g,←Retry.Live.correct,show Retry.Live.result 3=false by decide +kernel]
  exact ⟨by simp,modified g _ _⟩

/-- These are readings on the original site, downstream of the
change at 168. No alarm windows are used to decode the packet. -/
theorem packet (g : Ready x west 3) (k : Nat) :
    let read := fun (r : Nat → Row) (n : Nat) => r (662650+Retry.tick n) 42512
    Retry.block (read (run x)) (k+1)=Retry.data false ∧
    Retry.block (read (cut x)) (k+1)=Retry.flag := by
  have a : (fun n => run x (662650+Retry.tick n) 42512)=
      Retry.sent (source x) Serial.quiet := by
    funext n
    rw [Retry.raw,Retry.pin,source,run_add]
  have b : (fun n => cut x (662650+Retry.tick n) 42512)=
      Retry.sent (run (edit x) 558758) Serial.quiet := by
    funext n
    rw [Retry.raw,Retry.pin,show 662650+Retry.tick n=103892+(558758+Retry.tick n) by omega,
      resume,run_add]
  dsimp only
  rw [a,b,train (connected g),train (enabled g)]
  decide +kernel

end Rule30.TagRelay.Apex.Pin.Lamp.Live
