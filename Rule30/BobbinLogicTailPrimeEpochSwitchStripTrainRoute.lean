import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainBit

/-! In addition to updating its data bit, the register uses the
old data and the enable bit to select one of two output cells.
The preceding contents of both cells are unrestricted. -/
namespace Rule30.WriteChain.Strip.Head.Train

def packet (e d : Bool) := register e (d ^^ e)++[e && d,!e && d]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem process : ∀e d : Bool,
    allTails 6 (fun w =>
      same (pack (unit++(register e d++w))) 8 10 (packet e d))=true := by
  decide +kernel

theorem emits (e d : Bool) (v : Word) :
    (send (register e d++v)).take 13=packet e d := by
  rw [←radius _ ((register e d).length+6) _ (by simp [register]),List.take_append]
  exact certified (b:=packet e d) (by
    simp [pack,unit,car,register,packet])
    (checked (process e d) v)

def tail (e d : Bool) (v : Word) := (send (register e d++v)).drop 11

theorem puts (e d : Bool) (v : Word) :
    send (register e d++v)=register e (d ^^ e)++tail e d v ∧
    atBit (tail e d v) 0=(e && d) ∧ atBit (tail e d v) 1=(!e && d) := by
  have a := List.take_append_drop 13 (send (register e d++v))
  rw [emits] at a
  rw [tail,←a]
  exact ⟨rfl,rfl,rfl⟩

theorem room (e d : Bool) (v : Word) : (tail e d v).length=v.length+12 := by
  rw [tail,List.length_drop,length,List.length_append,show (register e d).length=11 by rfl]
  omega

theorem preserved (e d : Bool) (v w : Word) (h : tail e d v=tail e d w) : v=w := by
  have g : send (register e d++v)=send (register e d++w) := by
    rw [(puts e d v).1,(puts e d w).1,h]
  have k := congrArg (fun x => invert x 3) g
  dsimp only [send] at k
  rw [back,back] at k
  simpa using k

def store (e d : Bool) (v : Word) : Nat → Word
  | 0 => v
  | k+1 => tail e (result e d k) (store e d v k)

theorem runningStore (e d : Bool) (v : Word) (k : Nat) :
    mail (register e d++v) k=register e (result e d k)++store e d v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mail,ih,(puts _ _ _).1,result,store]

theorem space (e d : Bool) (v : Word) (k : Nat) :
    (store e d v k).length=v.length+12*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [store,room,ih];omega

theorem retains (e d : Bool) (v w : Word) (k : Nat)
    (h : store e d v k=store e d w k) : v=w := by
  induction k with
  | zero => exact h
  | succ k ih => rw [store,store] at h;exact ih (preserved _ _ _ _ h)

end Rule30.WriteChain.Strip.Head.Train
