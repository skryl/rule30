import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainLoop

/-! A conditional flip. The two input cells vary independently.
Three passes load the register. Each later pass either flips bit 9 or
leaves it alone and restores the other ten cells. -/
namespace Rule30.WriteChain.Strip.Head.Train

def pins (e d : Bool) : Word :=
  [!e,true,true,true,true,false,false,!d,false,false,true,false]

private def one (e d : Bool) : Word :=
  [false,false,!e,false,e,false,e,e || d,!e && d,e && !d,!d,true]

private def two (e d : Bool) : Word :=
  [false,false,!e,false,true,!e,e,e || d,e || !d,e && !d,e || !d] ++
    if e then [] else [false]

def register (e d : Bool) : Word :=
  [false,false,!e,false,true,!e,e,e || d,e || !d,d,true]

theorem read (e d : Bool) (v : Word) :
    atBit (register e d++v) 2=(!e) ∧ atBit (register e d++v) 9=d := ⟨rfl,rfl⟩

theorem flipOnly (e d : Bool) :
    (register e d).take 9=(register e (d ^^ e)).take 9 ∧
    (register e d).drop 10=(register e (d ^^ e)).drop 10 := by
  cases e <;> cases d <;> decide

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem firstLoad : ∀e d : Bool, Match (pins e d) (one e d)=true := by
  decide +kernel

private theorem secondLoad : ∀e d : Bool, Match (one e d) (two e d)=true := by
  decide +kernel

private theorem thirdLoad : ∀e d : Bool, Match (two e d) (register e d)=true := by
  decide +kernel

private theorem nextBit :
    ∀e d : Bool, Match (register e d) (register e (d ^^ e))=true := by
  decide +kernel

def Holds (x v : Word) := ∃z,v=x++z

private theorem carry {x y v : Word} (h : Holds x v) (l : y.length≤x.length)
    (f : Match x y=true) : Holds y (send v) := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨(send (x++z)).drop y.length,?_⟩
  have a := List.take_append_drop y.length (send (x++z))
  rw [emit l f] at a
  exact a.symm

theorem load (e d : Bool) (v : Word) :
    Holds (register e d) (mail (pins e d++v) 3) := by
  have a := carry (v:=pins e d++v) (y:=one e d) ⟨v,rfl⟩ (Nat.le_refl 12) (firstLoad e d)
  have b := carry (y:=two e d) a (show (two e d).length≤12 from by cases e <;> cases d <;> decide) (secondLoad e d)
  exact carry b (by cases e <;> cases d <;> decide) (thirdLoad e d)

theorem flip (e d : Bool) (v : Word) :
    Holds (register e (d ^^ e)) (send (register e d++v)) :=
  carry ⟨v,rfl⟩ (Nat.le_refl 11) (nextBit e d)

def result (e d : Bool) : Nat → Bool
  | 0 => d
  | n+1 => result e d n ^^ e

theorem held (e d : Bool) (v : Word) (n : Nat) :
    Holds (register e (result e d n)) (mail (pins e d++v) (3+n)) := by
  induction n with
  | zero => exact load e d v
  | succ n ih =>
    rw [Nat.add_succ 3 n,mail,result]
    obtain ⟨z,h⟩ := ih
    rw [h]
    exact flip e _ z

theorem parity (e d : Bool) (n : Nat) :
    result e d n=(d ^^ (e && (n%2==1))) := by
  induction n with
  | zero => cases e <;> cases d <;> rfl
  | succ n ih =>
    rw [result,ih]
    rcases (show n%2=0 ∨ n%2=1 by omega) with a|a
    · rw [a,show (n+1)%2=1 by omega]
      cases e <;> cases d <;> rfl
    rw [a,show (n+1)%2=0 by omega]
    cases e <;> cases d <;> rfl

end Rule30.WriteChain.Strip.Head.Train
