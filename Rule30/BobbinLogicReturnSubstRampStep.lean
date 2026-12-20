import Rule30.BobbinLogicReturnSubstRampCode

/-! A one-slot selector rewrites a separate arbitrary binary word. The
two noncommuting substitutions finish at the same phase after exactly
52 sweeps, leaving the word in the original format with an arbitrary
selected continuation in front. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Step
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
open Calls.Tail.Resonance.Launch (cut pulses)
open Data (tag payload)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def rewrite : Bool → Bool → Tape
  | false,false => [4,0,2,4]
  | false,true => [4,0]
  | true,false => [2,4,0]
  | true,true => [2]
def field (b : Bool) (w : Word) := w.flatMap (rewrite b)

def bridge : Tape := [1,4,1,2,3,4,0,1,1,1,2,2]
def lead := Drift.single bridge
def lane : Bool → Tape
  | false => [4,4,3,0,0,2,3,2]
  | true => [4,0,0,4,3,0,0,0,1,3,2]

def schedule : Tape :=
  [2,0,2,1,1,2,3,2,3,1,1,1,0,0,4,1,1,2,2,4,2,2,0,0,3,4,3,2,0,0,0,1,0,0]
def cursor (b : Bool) : Digit := if b then 2 else 3
def trigger := Drift.single schedule ++ Drift.shifts 4
def route (b : Bool) := (pulses b).tail ++ [cursor b]

theorem start (b : Bool) : Sends (pulses b) lead (lane b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem one (b i : Bool) : Sends (lane b) [tag i] (lane b) (rewrite b i) := by
  cases b <;> cases i <;> exact ⟨rfl,rfl⟩

theorem all (b : Bool) (w : Word) :
    Sends (lane b) (payload w) (lane b) (field b w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih => exact (one b i).join ih

theorem timing (b : Bool) : Sends (lane b) (cut b ++ trigger) (route b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

def layout (f : Bool → Tape) (w : Word) := block f ++ lead ++ payload w

theorem first (b : Bool) (f : Bool → Tape) (w : Word) :
    turns ⟨4,layout f w ++ cut b ++ trigger⟩ (Calls.Tail.Resonance.Launch.delay b)=⟨cursor b,f b ++ field b w⟩ := by
  have a : Sends (pulses b) (block f) (pulses b) (f b) :=
    fire (b:=b) (k:=label b) (by cases b <;> rfl) f
  have u := (((a.join (start b)).join (all b w)).join (timing b))
  have j := Fifo.Scale.closes (p:=4) (q:=cursor b) (i:=pulses b)
    (a:=layout f w ++ (cut b ++ trigger)) (by rw [layout,u.1];cases b <;> rfl)
  rw [layout,u.2,List.append_nil,List.append_nil,show (pulses b).length=Calls.Tail.Resonance.Launch.delay b from span _] at j
  rw [List.append_assoc,layout]
  exact j

def left (f : Bool → Tape) (w : Word) := Energy.literal 0 (layout f w) ++ [false,false,false]
def right := false::Energy.literal 4 trigger
def input (f : Bool → Tape) (w : Word) (b : Bool) := left f w ++ b::right

theorem installed (f : Bool → Tape) (w : Word) (b : Bool) :
    scan 0 (input f w b)=⟨4,layout f w ++ cut b ++ trigger⟩ := by
  have e : scan 0 [false,false,false,b,false]=⟨0,cut b⟩ := by cases b <;> rfl
  have a : input f w b=Energy.literal 0 (layout f w) ++
      ([false,false,false,b,false] ++ Energy.literal 4 trigger) := by
    rw [input,left,List.append_assoc]
    rfl
  rw [a,scan.append,Energy.install]
  change pre _ (scan 0 (_++_))=_
  rw [scan.append,e]
  change pre _ (pre _ (scan 0 (Energy.literal 4 _)))=_
  rw [Energy.install,List.append_assoc]
  rfl

def finish : Bool → Tape
  | false => [4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,0]
  | true => [4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,1,0,0,0,0,0,0,0,0,0,0,0,0]

def letter : Bool → Bool → Word
  | false,false => [false,false,true]
  | true,false => [false,true]
  | _,true => [false]

def update (b : Bool) (w : Word) := w.flatMap (letter b)
def prepare (f : Bool → Tape) (b : Bool) := Drift.command (cursor b) (finish b) (f b)

theorem recover (b i : Bool) :
    Sends (finish b) (rewrite b i) (finish b) (payload (letter b i)) := by
  apply Reel.sound
  cases b <;> cases i <;> decide +kernel

theorem compose (b : Bool) (w : Word) :
    Sends (finish b) (field b w) (finish b) (payload (update b w)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih =>
    rw [update,List.flatMap_cons,payload,List.map_append]
    exact (recover b i).join ih

def program (f : Bool → Tape) (w : Word) (b : Bool) :=
  input (prepare f) w b

theorem run (f : Bool → Tape) (w : Word) (b : Bool) :
    turns (scan 0 (program f w b)) 52=⟨0,f b ++ payload (update b w)⟩ := by
  have p := compose b w
  have c := Drift.written (cursor b) (finish b) (f b)
  rw [program,installed,show 52 = Calls.Tail.Resonance.Launch.delay b + (finish b).length by cases b <;> rfl,
    turns.add,first,prepare,c.run p.1,p.2,show Fifo.Scale.exit (cursor b) (finish b)=0 by
      cases b <;> rfl]

theorem readout (f : Bool → Tape) (w : Word) (b : Bool) (t : Nat) :
    read (program f w b) (stamp (program f w b) (52+t))=
      turns ⟨0,f b ++ payload (update b w)⟩ t := by
  rw [Fifo.exact,turns.add,run]

theorem halt (f : Bool → Tape) (w : Word) (b : Bool) :
    (∃t,line source (program f w b) t=[]) ↔ drains ⟨0,f b ++ payload (update b w)⟩ := by
  rw [Fifo.halt,Depth.drop _ 52,run]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Step
