import Rule30.WatchReadback

/-!
With the same left program for all 256 policies the data decide
whether to stop. On the continuing branch, an ordinary instruction
can use the new depth as its input without any reinitialization.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Store
open Gates (Op result)

def circuit (x n : Nat) (cs : List Nat) := start x n (release++cs)

variable {x : Nat} {g h : Op} {a b : Bool}

theorem ports (p : present x g h a b) (n : Nat) (cs : List Nat) :
    circuit x n cs 23=a ∧ circuit x n cs 24=b := by
  let r := tape (plan (hold 30 (hold (2*n) (release++cs))))
  have l := certified p
  have v (i : Nat) : build r (block x) (1+↑(7+i))=x.testBit i := by
    rw [Control.right,←Nat.testBit_shiftRight]
    exact congrArg (fun y : Nat => y.testBit i) (exposed 1 x)
  exact ⟨(v 15).trans l.first,(v 16).trans l.second⟩

theorem branch (p : present x g h a b) (n : Nat) (cs : List Nat)
    (f : result h a b=true) :
    First (circuit x n cs) (120+8*n+span (!(result g a b))) := by
  obtain ⟨i,j⟩ := later p n (release++cs)
  rw [f] at i
  exact j.completes (found i cs)

theorem resume (p : present x g h a b) (n : Nat) (cs : List Nat)
    (f : result h a b=false) :
    ∃ w, Held w (!(result g a b)) ∧ Gap (circuit x n cs) (165+8*n) (input cs w) := by
  obtain ⟨i,j⟩ := later p n (release++cs)
  rw [f] at i
  obtain ⟨u,v⟩ := forwarded i cs
  rw [show 165+8*n=120+8*n+45 by omega]
  exact ⟨_,u,j.trans v⟩

theorem consume (p : present x g h a b) (n : Nat) (c : Bool) (cs : List Nat)
    (f : result h a b=false) :
    let s := circuit x n (packet (.nand c)++cs)
    let t := 165+8*n
    run s t 2=(!(result g (s 23) (s 24))) ∧ run s t (-5)=c ∧
    run s (t+100) 2=(!(run s t 2 && run s t (-5))) ∧
    ∃ w, Gap s (t+100) (input cs w) := by
  obtain ⟨w,i,j⟩ := resume p n (packet (.nand c)++cs) f
  obtain ⟨u,v⟩ := apply_instruction (.nand c) cs i rfl
  obtain ⟨a,b⟩ := ports p n (packet (.nand c)++cs)
  dsimp only
  rw [a,b,(j.trans v).eq,j.eq,data,stored _ i,stored _ u]
  exact ⟨rfl,rfl,rfl,_,j.trans v⟩

/-- The longer final probe makes the entire program length even. -/
def finalTest : List Nat := [0,59,3]

private theorem finished {w : Nat} (h : w.testBit 0=true) :
    First (input finalTest w) 1 := by
  apply (jump finalTest (w <<< 1) (by simp [Nat.testBit_shiftLeft])).report
  rw [Control.gate]
  change (tick false (w <<< 1)).testBit 0=true
  rw [tick_zero,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  simp only [h];rfl

private theorem passed {w : Nat} (h : w.testBit 0=false) :
    ¬alarm.eventually (input finalTest w) := by
  rw [input,(jump finalTest (w <<< 1) (by simp [Nat.testBit_shiftLeft])).eventual]
  have z : (act (focus finalTest) (w <<< 1)).testBit 0=false := by
    change (tick false (w <<< 1)).testBit 0=false
    rw [tick_zero,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    simp only [h];rfl
  rw [(jump (rest finalTest) _ z).eventual]
  let x := tick false (act (focus finalTest) (w <<< 1))
  obtain ⟨p,q⟩ := safe_exit (high 5 x)
  change ¬alarm.eventually (launch [3] (high (5+54) x))
  rw [high_add,p.eventual]
  exact q.silent

theorem remaining (ops : List Instruction) {w : Nat} {q : Bool} (h : Held w q) :
    let s := input (train ops finalTest) w
    match verdict ops q with
    | none => ¬alarm.eventually s
    | some i => First s (100*i+1) := by
  induction ops generalizing w q with
  | nil =>
    cases q
    · exact passed h.value
    exact finished h.value
  | cons o ops ih =>
    simp only [step_train,verdict]
    cases a : Store.exit o q
    · obtain ⟨u,l⟩ := apply_instruction o (train ops finalTest) h a
      have y := ih u
      cases p : verdict ops (write o q) <;> dsimp only at y <;> rw [p] at y
      · exact mt l.eventual.mp y
      rename_i i
      change First _ (100*(i+1)+1)
      rw [show 100*(i+1)+1=100+(100*i+1) by omega]
      exact l.completes y
    exact Store.report o _ h a

def runProgram (x n : Nat) (ops : List Instruction) := circuit x n (train ops finalTest)

theorem schedule (p : present x g h a b) (n : Nat) (ops : List Instruction) :
    let s := runProgram x n ops
    let m := !(result g a b)
    if result h a b then First s (120+8*n+span m)
    else match verdict ops m with
      | none => ¬alarm.eventually s
      | some i => First s (165+8*n+(100*i+1)) := by
  dsimp only
  cases f : result h a b
  · obtain ⟨w,i,j⟩ := resume p n (train ops finalTest) f
    have r := remaining ops i
    dsimp only at r
    cases z : verdict ops (!(result g a b)) <;> rw [z] at r
    · exact mt j.eventual.mp r
    rename_i i
    exact j.completes (n:=100*i+1) r
  exact branch p n _ f

theorem duration (n : Nat) (ops : List Instruction) :
    (plan (hold 30 (hold (2*n) (release++train ops finalTest)))).length=
      230+8*n+100*ops.length := by
  rw [hold_length,hold_length,Replay.charge,Store.duration,
    show (plan finalTest).length=65 by decide,show (plan release).length=45 by decide +kernel]
  omega

theorem aligned (x n : Nat) (ops : List Instruction) (i : Nat)
    (hi : 155*(23+4*n+10*ops.length)≤i) :
    runProgram x (5*n) ops (-↑i)=ground 0 i := by
  let c := hold 30 (hold (2*(5*n)) (release++train ops finalTest))
  have d : (plan c).length=230+8*(5*n)+100*ops.length := duration _ _
  have hw : Control.span (plan c)=155*(23+4*n+10*ops.length) := by rw [Control.span,d];omega
  have f := Control.fixed (plan c) (by omega) (i-Control.span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  change launch c (block x) _=_
  rw [launch,Control.left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [wall,List.length_ofFn]
  omega

end Rule30.Watched.Control.Edge.Policy
