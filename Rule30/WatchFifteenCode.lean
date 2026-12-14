import Rule30.WatchFifteenAlarm

/-!
Two fixed-tail encodings, one for each controller. The literal
payload, number of blocks, and optional continuation are data.
-/
namespace Rule30.Watched.Control.Fifteen

def background : Period :=
  ⟨List.ofFn fun i : Fin 15 => ground 0 i.val, by rw [List.length_ofFn];omega⟩

theorem background_read (i : Nat) : background.read i=ground 0 i := by
  have a : column (i%15)=column i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i<15
      · rw [Nat.mod_eq_of_lt h]
      rw [show i%15=(i-15)%15 by omega,ih (i-15) (by omega)]
      exact (periodic (i-15)).symm.trans (congrArg column (show i-15+15=i by omega))
  simp only [background,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,ground,field,a]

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
  · rw [if_pos (show i<(code x).start w from l),state,build,if_pos (by omega)]
    change background.read (1-i-1).toNat=ground 0 (-i).toNat
    rw [background_read,show (1-i-1).toNat=(-i).toNat by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [if_neg (show ¬1+↑j<(code x).start w by change ¬1+↑j<(1:Int);omega),state,Control.right]
  simp only [code,List.length_ofFn,show (1+↑j-(1:Int)).toNat=j by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
  rename_i h
  rw [short _ _ (by omega)]
  simp [Period.read]

namespace Gate

open Store

def turnsCode (r : Nat) := (List.replicate r [2,3,0,0]).flatten
def instructions (d : Nat) (cs : List Nat) := turnsCode (4*d)++(receive++cs)

theorem stages (r : Nat) : plan (turnsCode r)=bits r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [turnsCode,List.replicate_succ,List.flatten_cons,plan,List.flatMap_append]
    rw [turnsCode,plan] at ih
    rw [ih,Nat.add_comm r 1,time]
    rfl

theorem controls (d : Nat) (cs : List Nat) :
    plan (instructions d cs)=program d cs := by
  rw [instructions,plan,List.flatMap_append,List.flatMap_append]
  rw [program,←stages]
  rfl

theorem duration (d : Nat) (ops : List Instruction) :
    (plan (instructions d (train ops probe))).length=36*d+90+100*ops.length := by
  rw [controls,program,List.length_append,size,List.length_append,receive_time,Store.duration,
      show (plan probe).length=60 by decide]
  omega

theorem layout (d x : Nat) (cs : List Nat) :
    start d x cs=launch (instructions d cs) (pack d x) := by
  rw [launch,controls]
  rfl

theorem automatic (k x : Code Nat) (w : List Bool) :
    (code (fun v => pack (k v) (x v))).row w=seed (k w) (x w) :=
  encoded _ _

theorem programmed (k x : Code Nat) (ops : Code (List Instruction)) (w : List Bool) :
    let cs := fun v => instructions (k v+4) (train (ops v) probe)
    (encoding cs (fun v => pack (k v+4) (x v))).row w=full (k w) (x w) (ops w) := by
  rw [full,layout]
  apply Control.encoded
  rw [duration]
  omega

theorem aligned (n x i : Nat) (ops : List Instruction)
    (hi : 155*(18*n+9+10*ops.length)≤i) :
    start (5*n) x (train ops probe) (-↑i)=Control.ground 0 i := by
  let c := instructions (5*n) (train ops probe)
  have j : (plan c).length=36*(5*n)+90+100*ops.length := duration _ _
  have k : span (plan c)=155*(18*n+9+10*ops.length) := by rw [span,j];omega
  have f := Control.fixed (plan c) (by omega) (i-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  rw [layout,launch,Control.left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [Control.wall,List.length_ofFn]
  omega

end Gate
end Rule30.Watched.Control.Fifteen
