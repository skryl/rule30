import Rule30.WatchProgram

/-!
The controller is a finite patch, not an external stream. One
period on each side works for all even-length command streams.
-/
namespace Rule30.Watched.Control

def wall : Period :=
  ⟨List.ofFn fun i : Fin 155 => ground 0 i.val, by rw [List.length_ofFn];omega⟩

theorem wall_read (i : Nat) : wall.read i=ground 0 i := by
  have a : column (i%155)=column i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i<155
      · rw [Nat.mod_eq_of_lt h]
      rw [show i%155=(i-155)%155 by omega,ih (i-155) (by omega)]
      exact (periodic (i-155)).symm.trans (congrArg column (show i-155+155=i by omega))
  simp only [wall,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,ground,field,a]

def width (cs : List Nat) := span (plan cs)

def base (cs : List Nat) : Int := 1-↑(width cs)
def patch (cs : List Nat) (x : Nat) :=
  List.ofFn fun i : Fin (width cs+x.log2+1) => launch cs x (base cs+↑i.val)

abbrev Code (α : Type) := List Bool → α

def encoding (cs : Code (List Nat)) (x : Code Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := base (cs w)
  data w := patch (cs w) (x w)

theorem encoded (cs : Code (List Nat)) (x : Code Nat) (w : List Bool)
    (even : (plan (cs w)).length%2=0) :
    (encoding cs x).row w=launch (cs w) (x w) := by
  funext i
  rw [Encoding.row]
  by_cases lt : i<base (cs w)
  · rw [if_pos (show i<(encoding cs x).start w from lt)]
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑(j+width (cs w)) := by
      unfold base at lt
      exact ⟨(-i).toNat-width (cs w),by omega⟩
    rw [launch,left]
    change wall.read (base (cs w)- -↑(j+width (cs w))-1).toNat=
      tape (plan (cs w)) (j+span (plan (cs w)))
    rw [fixed _ even,wall_read,show (base (cs w)- -↑(j+width (cs w))-1).toNat=j by
      unfold base;omega]
  rw [if_neg (show ¬i<(encoding cs x).start w from lt)]
  dsimp only [encoding]
  by_cases b : (i-base (cs w)).toNat<(patch (cs w) (x w)).length
  · rw [dif_pos b]
    simp only [patch,List.get_eq_getElem,List.getElem_ofFn,show base (cs w)+↑(i-base (cs w)).toNat=i by omega]
  rw [dif_neg b]
  simp only [patch,List.length_ofFn] at b
  unfold base at b
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [launch,right,short _ _ (by omega)]
  simp [Period.read]

theorem encoded_correct (cs : Code (List Nat)) (x : Code Nat) (w : List Bool)
    (even : (plan (cs w)).length%2=0) :
    alarm.eventually ((encoding cs x).row w) ↔ Halts advance finished (cs w,x w) := by
  rw [encoded cs x w even,correct]

theorem hold_length (m : Nat) (cs : List Nat) :
    (plan (hold m cs)).length=4*m+(plan cs).length := by
  induction m with
  | zero => simp [hold]
  | succ m ih =>
    rw [hold_succ]
    change (op 3++plan (hold m cs)).length=_
    rw [List.length_append,ih,show (op 3).length=4 by decide]
    omega

theorem duration (m : Nat) : (plan (program m)).length=4*m+60 := by
  rw [program,hold_length]
  rfl


theorem any_program (m : Code Nat) (x : Code Nat) (w : List Bool) :
    let e := encoding (fun v => program (m v)) (fun v => x v <<< 1)
    e.row w=input (program (m w)) (x w) := by
  apply encoded
  rw [duration]
  omega

end Rule30.Watched.Control
