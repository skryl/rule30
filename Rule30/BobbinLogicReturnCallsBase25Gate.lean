import Rule30.BobbinLogicReturnCallsBase25

/-! A pair of six-sweep signals selects one of two arbitrary payloads.
The last 21 sweeps of the pop may be handled separately. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [1,1,0,0,1,0,4,0,0,3,1,2,1,3,3,1,0,0,0,2,1,1,0,0,0,3,3,1,4,0,0,1,1]
  | false, ⟨1,_⟩ => [1,4,0,2,0,0,3,1,1,1,1,2,3,3,3,2,0,3,1,1,0,0,0,0,1,1,1,1,0,0,1,1,1]
  | false, ⟨2,_⟩ => [1,1,1,4,2,0,3,1,1,3,4,0,4,0,2,0,3,0,1,1,0,0,0,3,3,1,1,4,1,1,4,1,1,1]
  | false, ⟨3,_⟩ => [1,1,0,0,1,0,0,0,3,1,1,1,1,3,3,1,0,3,3,0,0,1,1,1,1,0,0,1,1,1]
  | false, _ => [1,1,0,0,0,1,4,3,1,2,2,2,2,4,3,0,3,0,0,3,3,4,0,0,3,1,1,1,2,0,3,3,0,3,3,1]
  | true, ⟨0,_⟩ => [1,4,3,1,1,2,2,2,2,3,3,1,1,0,3,1,3,4,1,1,1,1,0,0,0,1,1,1]
  | true, ⟨1,_⟩ => [1,4,3,1,0,3,2,0,3,0,1,1,1,0,1,1,0,0,0,0,3,3,1,1,4,1,1,1]
  | true, ⟨2,_⟩ => [1,4,3,1,1,0,3,2,0,3,0,1,1,1,0,1,1,0,0,0,0,3,3,1]
  | true, ⟨3,_⟩ => [1,4,3,1,1,1,3,3,1,1,1,0,3,3,1,0,0,1,1]
  | true, _ => [1,1,0,0,0,1,1,4,0,0,3,1,1,1,2,1,1,1,4,1,0,3,3,0,3,3,1]

def link : Tape := [1,1,1,0,0,0,3,1,1,1,1,2,2,1,1,0,0,1,2,2,2,4,3,2,2,0,0,3,1,1,1,0,0,3]

def raised (b : Bool) : Tape :=
  if b then [2,4,4,1,1,4]
  else [4,4,0,1,4,4]

def endPath (b : Bool) : Tape :=
  if b then [1,1,4,1,1,0,0,1,0,4,1,1,4,4,3,0,3,0]
  else [1,0,2,0,1,4,0,1,0,4,4,4,4,1,4,2,2,0]

theorem relay (b : Bool) : Sends (signal b) link (raised b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem letter (a b : Bool) (i : Digit) :
    Sends (signal b) (packet a i) (signal b) (if a=b then [i] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem select (a b : Bool) (u : Tape) :
    Sends (signal b) (u.flatMap (packet a)) (signal b) (if a=b then u else []) := by
  by_cases h : a=b
  · rw [if_pos h]
    have g (i : Digit) : Sends (signal b) (packet a i) (signal b) [i] := by
      simpa [h] using letter a b i
    simpa using Race.encode (u:=fun i => [i]) g u
  rw [if_neg h]
  exact Race.erased (fun i => by simpa [h] using letter a b i) u

def pair (f : Bool → Tape) :=
  (f false).flatMap (packet false) ++ (f true).flatMap (packet true) ++ link

theorem choose (b : Bool) (f : Bool → Tape) :
    Sends (signal b) (pair f) (raised b) (f b) := by
  have h := ((select false b (f false)).join (select true b (f true))).join (relay b)
  cases b <;> simpa [pair] using h

def controller (f : Bool → Tape) :=
  pair (fun b => convert (internal b++bridge b) (endPath b) (f b))

theorem stage (b : Bool) (f : Bool → Tape) :
    Sends (active b) (controller f) ((initial b).tail++[0]) (f b) := by
  have h := (choose b (fun i => convert (internal i++bridge i) (endPath i) (f i))).thenRun
    (realizes (internal b++bridge b) (endPath b) (f b) (by cases b <;> rfl))
  rw [active,List.append_assoc]
  have e : raised b++endPath b=(initial b).tail++[0] := by cases b <;> rfl
  rw [←e]
  exact h

def resume (v : Tape) := convert restore (restore.tail++[1]) v

theorem ready (v : Tape) :
    Sends restore (resume v) (restore.tail++[1]) v :=
  realizes _ _ _ (by rfl)

def install (f : Bool → Tape) := controller (fun b => resume (f b))

theorem dispatch (b : Bool) (f : Bool → Tape) :
    Sends (active b++restore) (install f) ((initial b++restore).tail++[1]) (f b) := by
  have h := (stage b (fun i => resume (f i))).thenRun (ready (f b))
  rw [show (initial b++restore).tail++[1]=
      ((initial b).tail++[0])++(restore.tail++[1]) by cases b <;> rfl]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25
