import Rule30.WatchStaggerSwitch

/-!
Finite patches for the binary register with count selection. Both distant
tails have the same phase for every program, count and opcode.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store


def instructions (r : Nat) (cs : List Nat) :=
  commands (10*(r+8)-1)++(3::(route++cs))

theorem controls (r : Nat) (cs : List Nat) :
    plan (instructions r cs)=program (r+8) cs := by
  have e : commands (10*(r+8))=commands (10*(r+8)-1)++[2] := by
    conv => lhs;rw [show 10*(r+8)=10*(r+8)-1+1 by omega]
    rw [commands,List.replicate_succ'];rfl
  rw [instructions,program,e,plan,plan,List.flatMap_append,List.flatMap_append,List.append_assoc]
  simp only [List.flatMap_cons,List.flatMap_append,send,plan]
  rfl

theorem duration (r : Nat) (ops : List Instruction) :
    (plan (instructions r (train ops probe))).length=30*r+388+100*ops.length := by
  rw [controls,program,List.length_append,time,List.length_append,send_time,Store.duration,
      show (plan probe).length=60 by decide]
  omega

theorem right_word (d r x : Nat) (ops : List Instruction) :
    full d r x ops=launch (instructions r (train ops probe)) (pack (d+8) x) := by
  rw [launch,controls]
  rfl

theorem fixed_program (d r x : Code Nat) (ops : Code (List Instruction))
    (w : List Bool) :
    let cs := fun v => instructions (r v) (train (ops v) probe)
    (encoding cs (fun v => pack (d v+8) (x v))).row w=
      full (d w) (r w) (x w) (ops w) := by
  rw [right_word]
  apply Control.encoded
  rw [duration]
  omega

set_option maxRecDepth 6000 in
theorem aligned (d r x i : Nat) (ops : List Instruction)
    (hi : 155*(3*r+38+10*ops.length)≤i) :
    full d r x ops (-↑(i+124))=ground 0 i := by
  let c := instructions r (train ops probe)
  have j : (plan c).length=30*r+388+100*ops.length := duration _ _
  have k : span (plan c)=155*(3*r+38+10*ops.length)+124 := by rw [span,j];omega
  have f := Control.fixed (plan c) (by omega) (i+124-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  rw [right_word,launch,Control.left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [Control.wall,List.length_ofFn]
  omega

end Rule30.Watched.Control.Twelve.Stagger
