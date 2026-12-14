import Rule30.WatchDivert

/-!
Finite patches for the two-input binary register. Both distant
tails have the same phase for every program, count and opcode.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

open Store
open Gates (Op)

def instructions (g : Op) (r : Nat) (cs : List Nat) :=
  commands (10*(r+4)-1)++(3::(route g++cs))

theorem controls (g : Op) (r : Nat) (cs : List Nat) :
    plan (instructions g r cs)=program g (r+4) cs := by
  have e : commands (10*(r+4))=commands (10*(r+4)-1)++[2] := by
    conv => lhs;rw [show 10*(r+4)=10*(r+4)-1+1 by omega]
    rw [commands,List.replicate_succ'];rfl
  rw [instructions,program,e,plan,plan,List.flatMap_append,List.flatMap_append,List.append_assoc]
  simp only [List.flatMap_cons,List.flatMap_append,send,plan]
  rfl

theorem duration (g : Op) (r : Nat) (ops : List Instruction) :
    (plan (instructions g r (train ops probe))).length=30*r+244+100*ops.length := by
  rw [controls,program,List.length_append,time,List.length_append,send_length,Store.duration,
      show (plan probe).length=60 by decide]
  omega

theorem right_word (g : Op) (d r x : Nat) (ops : List Instruction) :
    full g (d+4) (r+4) x ops=launch (instructions g r (train ops probe)) (pack (d+4) x) := by
  rw [launch,controls]
  rfl

theorem fixed_program (g : Code Op) (d r x : Code Nat) (ops : Code (List Instruction))
    (w : List Bool) :
    let cs := fun v => instructions (g v) (r v) (train (ops v) probe)
    (encoding cs (fun v => pack (d v+4) (x v))).row w=
      full (g w) (d w+4) (r w+4) (x w) (ops w) := by
  rw [right_word]
  apply Control.encoded
  rw [duration]
  omega

set_option maxRecDepth 6000 in
theorem aligned (g : Op) (d r x i : Nat) (ops : List Instruction)
    (hi : 155*(3*r+24+10*ops.length)≤i) :
    full g (d+4) (r+4) x ops (-↑(i+62))=ground 0 i := by
  let c := instructions g r (train ops probe)
  have j : (plan c).length=30*r+244+100*ops.length := duration _ _ _
  have k : span (plan c)=155*(3*r+24+10*ops.length)+62 := by rw [span,j];omega
  have f := Control.fixed (plan c) (by omega) (i+62-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  rw [right_word,launch,Control.left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [Control.wall,List.length_ofFn]
  omega

end Rule30.Watched.Control.Twelve.Quarter
