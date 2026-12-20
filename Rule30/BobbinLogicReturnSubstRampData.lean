import Rule30.BobbinLogicTailResonanceLaunch

/-! The phase-four timer also acts on an independent input stream.
The selected bank dispatches an arbitrary command, then the old
stream appears as one of two different suffix codes. Neither the
command nor the timing words depend on the stream or its length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Data
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
open Calls.Tail.Resonance.Launch (cut pulses)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def tag (i : Bool) : Digit := if i then 1 else 2
def payload (w : Word) := w.map tag

def rewrite : Bool → Bool → Tape
  | false,false => [2,4,3]
  | false,true => [2]
  | true,false => [4,2]
  | true,true => [4]

def field (b : Bool) (w : Word) := w.flatMap (rewrite b)

def bridge : Tape := [1,4,1,2,3,4,0,1,1,1,1,0,1,1,1,2,2]
def lead := Drift.single bridge
def lane : Bool → Tape
  | false => [4,4,3,0,0,2,4,2]
  | true => [4,0,0,4,3,0,0,0,1,4,2]

def schedule : Tape :=
  [2,0,0,2,1,1,1,2,1,1,2,2,2,1,2,2,3,2,2,3,1,0,1,2,3,0,0,2,2,2,3,1,0,0]
def trigger := Drift.single schedule ++ Drift.shifts 4
def route (b : Bool) := (pulses b).tail ++ [2]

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

def setup (f : Bool → Tape) (w : Word) := block f ++ lead ++ payload w

theorem run (b : Bool) (f : Bool → Tape) (w : Word) :
    turns ⟨4,setup f w ++ cut b ++ trigger⟩ (Calls.Tail.Resonance.Launch.delay b)=⟨2,f b ++ field b w⟩ := by
  have a : Sends (pulses b) (block f) (pulses b) (f b) :=
    fire (b:=b) (k:=label b) (by cases b <;> rfl) f
  have u := (((a.join (start b)).join (all b w)).join (timing b))
  have j := Fifo.Scale.closes (p:=4) (q:=2) (i:=pulses b)
    (a:=setup f w ++ (cut b ++ trigger)) (by rw [setup,u.1];cases b <;> rfl)
  rw [setup,u.2,List.append_nil,List.append_nil,show (pulses b).length=Calls.Tail.Resonance.Launch.delay b from span _] at j
  rw [List.append_assoc,setup]
  exact j

def left (f : Bool → Tape) (w : Word) := Energy.literal 0 (setup f w) ++ [false,false,false]
def right := false::Energy.literal 4 trigger
def input (f : Bool → Tape) (w : Word) (b : Bool) := left f w ++ b::right

theorem installed (f : Bool → Tape) (w : Word) (b : Bool) :
    scan 0 (input f w b)=⟨4,setup f w ++ cut b ++ trigger⟩ := by
  have e : scan 0 [false,false,false,b,false]=⟨0,cut b⟩ := by cases b <;> rfl
  have a : input f w b=Energy.literal 0 (setup f w) ++
      ([false,false,false,b,false] ++ Energy.literal 4 trigger) := by
    rw [input,left,List.append_assoc]
    rfl
  rw [a,scan.append,Energy.install]
  change pre _ (scan 0 (_++_))=_
  rw [scan.append,e]
  change pre _ (pre _ (scan 0 (Energy.literal 4 _)))=_
  rw [Energy.install,List.append_assoc]
  rfl

theorem readout (f : Bool → Tape) (w : Word) (b : Bool) (t : Nat) :
    read (input f w b) (stamp (input f w b) (Calls.Tail.Resonance.Launch.delay b+t))=turns ⟨2,f b ++ field b w⟩ t := by
  rw [Fifo.exact,installed,turns.add,run]

theorem halt (f : Bool → Tape) (w : Word) (b : Bool) :
    (∃t,line source (input f w b) t=[]) ↔ drains ⟨2,f b ++ field b w⟩ := by
  rw [Fifo.halt,installed,Depth.drop _ (Calls.Tail.Resonance.Launch.delay b),run]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Data
