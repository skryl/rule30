import Rule30.DoubleRelayBobbinTrackSoloFenceReefOps

/-! All twenty-seven ternary maps as products of exactly three primitive instructions. Each map takes eighteen ordinary ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Script
open Token Cmd

def triple : Token → Token → Token → List Cmd
  | gap,gap,gap => [flag,flag,flag]
  | gap,gap,high => [flag,swap,swap]
  | gap,gap,low => [flag,swap,Cmd.cycle]
  | gap,high,gap => [swap,Cmd.cycle,flag]
  | gap,high,high => [swap,keep,Cmd.cycle]
  | gap,high,low => [Cmd.cycle,Cmd.cycle,Cmd.cycle]
  | gap,low,gap => [swap,Cmd.cycle,keep]
  | gap,low,high => [Cmd.cycle,Cmd.cycle,swap]
  | gap,low,low => [swap,keep,swap]
  | high,gap,gap => [swap,keep,flag]
  | high,gap,high => [Cmd.cycle,keep,Cmd.cycle]
  | high,gap,low => [swap,Cmd.cycle,Cmd.cycle]
  | high,high,gap => [flag,swap,flag]
  | high,high,high => [flag,flag,Cmd.cycle]
  | high,high,low => [keep,flag,Cmd.cycle]
  | high,low,gap => [swap,swap,Cmd.cycle]
  | high,low,high => [Cmd.cycle,flag,Cmd.cycle]
  | high,low,low => [swap,flag,swap]
  | low,gap,gap => [swap,keep,keep]
  | low,gap,high => [swap,Cmd.cycle,swap]
  | low,gap,low => [Cmd.cycle,keep,swap]
  | low,high,gap => [swap,swap,swap]
  | low,high,high => [swap,flag,Cmd.cycle]
  | low,high,low => [Cmd.cycle,flag,swap]
  | low,low,gap => [flag,swap,keep]
  | low,low,high => [keep,flag,swap]
  | low,low,low => [flag,flag,swap]

/-- Every map on three states. The row positions of commands
and output do not depend on the chosen map. -/
def emit (f : Token → Token) := triple (f gap) (f high) (f low)

theorem emit_length (f : Token → Token) : (emit f).length=3 := by
  unfold emit
  cases f gap <;> cases f high <;> cases f low <;> rfl

private theorem tab (a b c q : Token) : eval (triple a b c) q=
    match q with | gap => a | high => b | low => c := by
  cases a <;> cases b <;> cases c <;> cases q <;> rfl

theorem complete (f : Token → Token) (q : Token) : eval (emit f) q=f q := by
  rw [emit,tab]
  cases q <;> rfl

def compile (fs : List (Token → Token)) : List Cmd := fs.flatMap emit

theorem length (fs : List (Token → Token)) : (compile fs).length=3*fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (emit f++compile fs).length=_
    rw [List.length_append,emit_length,ih,List.length_cons]
    omega

theorem machine (fs : List (Token → Token)) (q : Token) :
    eval (compile fs) q=fs.foldl (fun a f => f a) q := by
  induction fs generalizing q with
  | nil => rfl
  | cons f fs ih =>
    change eval (emit f++compile fs) q=_
    rw [append,complete,ih]
    rfl

end Script

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
