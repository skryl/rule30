import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainCar

/-! A uniform countdown with a growing, injectively updated body.
The first eight data bits test the count for all of the encodings
used below. -/
namespace Rule30.WriteChain.Strip.Head.Train

def mail (v : Word) : Nat → Word
  | 0 => v
  | n+1 => send (mail v n)

theorem mailLength (v : Word) (n : Nat) : (mail v n).length=v.length+12*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mail,length,ih];omega

theorem addMail (v : Word) (m n : Nat) : mail v (m+n)=mail (mail v m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg send ih

theorem lineLength (v : Word) (n : Nat) : (line n v).length=v.length+12*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line,List.length_append,show unit.length=12 by rfl,ih]
    omega

theorem pass (v : Word) (n : Nat) :
    tape (line (n+1) v) 3=line n (send v) :=
  traverse v n

theorem loop (v : Word) (m n : Nat) :
    let w := line (m+n) v
    tape w (3*m)=line n (mail v m) ∧ elapsed w (3*m)=8*m ∧ passed w (3*m)=4*m := by
  dsimp only
  induction m generalizing v with
  | zero => simp [tape,mail,elapsed,passed]
  | succ m ih =>
    obtain ⟨e,t,p⟩ := ih (send v)
    have y := clock (line (m+n) v)
    change elapsed (line (m+n+1) v) 3=8 ∧ passed (line (m+n+1) v) 3=4 at y
    rw [Nat.succ_add,show 3*(m+1)=3+3*m by omega,split,splitTime,splitPlace,
      pass,y.1,y.2,e,t,p]
    have a := addMail v 1 m
    rw [Nat.add_comm 1 m] at a
    rw [a]
    exact ⟨rfl,by omega,by omega⟩

theorem arrives (v : Word) (m : Nat) :
    tape (line m v) (3*m)=mail v m ∧ elapsed (line m v) (3*m)=8*m ∧
      passed (line m v) (3*m)=4*m :=
  loop v m 0

theorem undo (v : Word) (m : Nat) :
    invert (mail v m) (3*m)=line m v := by
  rw [←(arrives v m).1,back]

end Rule30.WriteChain.Strip.Head.Train
