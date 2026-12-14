import Rule30.WatchFar

/-!
Explicit finite-patch encodings for the autonomous countdown and
the compare, test and continue program.
-/
namespace Rule30.Watched.Control.Twelve

def background : Period :=
  ⟨List.ofFn fun i : Fin 12 => wall 0 (-↑i.val),by simp⟩

theorem background_read (n : Nat) : background.read n=wall 0 (-↑n) := by
  simp only [background,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [wall,wall,show ((-↑(n%12):Int)%12).toNat=((-↑n:Int)%12).toNat by omega]

def code (x : Code Nat) : Encoding where
  left := background
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin ((x w).log2+1) => (x w).testBit i.val

theorem encoded (x : Code Nat) (w : List Bool) :
    (code x).row w=state 0 (x w) := by
  funext i
  rw [Encoding.row]
  by_cases l : i<1
  · rw [if_pos (show i<(code x).start w from l),left _ _ (by omega)]
    change background.read (1-i-1).toNat=wall 0 i
    rw [background_read,show (-↑(1-i-1).toNat:Int)=i by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [if_neg (show ¬1+↑j<(code x).start w by change ¬1+↑j<(1:Int);omega),right]
  simp only [code,List.length_ofFn,show (1+↑j-(1:Int)).toNat=j by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
  rename_i h
  rw [short _ _ (by omega)]
  simp [Period.read]

theorem fixed_count (n x : Code Nat) (w : List Bool) (h : (x w).testBit 0=true) :
    First ((code (fun v => pack (n v) (x v))).row w) (30*n w) := by
  rw [encoded]
  exact report h _

namespace Cargo
open Store

def instructions (r : Nat) (cs : List Nat) :=
  commands (10*(r+2)-1)++(3::0::0::4::3::5::3::3::3::cs)

theorem controls (r : Nat) (cs : List Nat) :
    plan (instructions r cs)=program (r+2) cs := by
  have e : commands (10*(r+2))=commands (10*(r+2)-1)++[2] := by
    conv => lhs;rw [show 10*(r+2)=10*(r+2)-1+1 by omega]
    rw [commands,List.replicate_succ'];rfl
  rw [instructions,program,e,plan,plan,List.flatMap_append,List.flatMap_append,List.append_assoc]
  rfl

theorem duration (r : Nat) (ops : List Instruction) :
    (plan (instructions r (train ops probe))).length=30*r+150+100*ops.length := by
  rw [controls,program,List.length_append,time,List.length_append,send_time,Store.duration,
      show (plan probe).length=60 by decide]
  omega

theorem right_word (d r x : Nat) (ops : List Instruction) :
    full d r x ops=launch (instructions r (train ops probe)) (pack (d+2) x) := by
  rw [launch,controls]
  rfl

theorem fixed_program (d r x : Code Nat) (ops : Code (List Instruction)) (w : List Bool) :
    let cs := fun v => instructions (r v) (train (ops v) probe)
    (encoding cs (fun v => pack (d v+2) (x v))).row w=full (d w) (r w) (x w) (ops w) := by
  rw [right_word]
  apply Control.encoded
  rw [duration]
  omega

theorem aligned (d r x i : Nat) (ops : List Instruction)
    (hi : 155*(3*r+15+10*ops.length)≤i) :
    full d r x ops (-↑i)=ground 0 i := by
  let c := instructions r (train ops probe)
  have j : (plan c).length=30*r+150+100*ops.length := duration _ _
  have k : span (plan c)=155*(3*r+15+10*ops.length) := by rw [span,j];omega
  have f := Control.fixed (plan c) (by omega) (i-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  rw [right_word,launch,Control.left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [Control.wall,List.length_ofFn]
  omega

end Cargo
end Rule30.Watched.Control.Twelve
