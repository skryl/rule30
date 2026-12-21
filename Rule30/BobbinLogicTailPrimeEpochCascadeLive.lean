import Rule30.BobbinLogicTailPrimeEpochCascadeRepeat

/-!
The actual outputs of the first two beats of this cascade are used
again, unchanged at the next invocation. The intervening 126 beats
are ordinary Rule 30 evolution on the same row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade.RepeatGate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def exampleRow (s : Tape) := row 994 true false s

def visit (s : Tape) (j : Nat) := data (exampleRow s) (128*j)
def after (s : Tape) (j n : Nat) := data (exampleRow s) (128*j+n)

theorem later (s : Tape) (j n : Nat) : after s j n=age n (visit s j) := by
  rw [after,visit,exampleRow,row,launched,launched,Nat.add_comm,compose]

theorem lap (s : Tape) (j : Nat) : visit s (j+1)=age 128 (visit s j) := by
  rw [visit,Nat.mul_succ]
  exact later _ _ _

theorem returns (s : Tape) (j : Nat) : Same 29 (visit s j) (start s) := by
  induction j with
  | zero =>
    rw [visit,exampleRow,row,launched,Nat.mul_zero]
    exact fun _ _ => rfl
  | succ j ih =>
    rw [lap]
    exact (ih.later 128).trans (circuit s).1

private theorem triggered (s : Tape) :
    let t := age 1 (start s)
    let v := age 2 (start s)
    t 29=(!s 0) ∧ t 30=s 1 ∧ v 29=t 29 ∧ v 30=(t 30 ^^ (!t 29)) := by
  have h : PairLaw 994 (start s) (age 1 (start s)) (age 2 (start s)) :=
    cascade ⟨994,by decide⟩ true false s
  obtain ⟨a,b,c,_,d,e⟩ := h
  have f : (age 1 (start s) 0,age 1 (start s) 1)=(false,true) := a
  have g : age 1 (start s) 29=(s 0 ^^ true) := by
    have b0 : age 1 (start s) 29=(s 0 ^^ read 994 true false) := b
    rwa [show read 994 true false=true by decide] at b0
  have q : ∀a : Bool, use 994 false true a=(!a) := by decide
  rw [(Prod.mk.inj f).1,(Prod.mk.inj f).2,q] at e
  exact ⟨by simpa only [Bool.xor_true] using g,c,d,e⟩

theorem live (s : Tape) (j : Nat) :
    let u := visit s j
    let v := after s j 1
    let w := after s j 2
    let n := visit s (j+1)
    v 29=(!u 29) ∧ v 30=u 30 ∧
    w 29=v 29 ∧ w 30=(v 30 ^^ (!v 29)) ∧
    n 29=w 29 ∧ n 30=w 30 := by
  let d := drop (visit s j) 29
  have e : visit s j=start d := recode (i:=⟨994,by decide⟩) (returns s j)
  have z := triggered d
  have t := (circuit d).2
  dsimp only at *
  rw [later,later,lap]
  have y : visit s j 29=d 0 := rfl
  have u : visit s j 30=d 1 := rfl
  rw [y,u,e]
  rcases z with ⟨a,b,c,f⟩
  exact ⟨a,b,c,f,by rw [c,a,t.1],by rw [f,b,a,Bool.not_not,t.2]⟩

end Field.Pair.Prime.Epoch.Half.Memory.Cascade.RepeatGate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
