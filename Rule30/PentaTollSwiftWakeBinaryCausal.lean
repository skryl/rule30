import Rule30.PentaTollSwiftWakeBinaryGate

/-!
A controlled comparison begins on the first generated row of
any block. Both high answers depend on the very same carry cell.
Flipping just that cell flips the high sum, and flips the output
carry exactly when the high operands differ. This persists through
all subsequent returns of the fourteen-cell prefix.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
open Split.Full (carry sum)
set_option Elab.async false
set_option maxHeartbeats 1500000

def obtainRow (a b d e : Bool) (n : Nat) :=
  run (seed a b d e) (block n+1)

def withCarry (a b d e c : Bool) (n : Nat) :=
  if c=(d && e) then obtainRow a b d e n
  else Stream.flip (obtainRow a b d e n) (↑(block n)+7)

def actual (a b d e : Bool) (n : Nat) :=
  withCarry a b d e (d && e) n

def opposite (a b d e : Bool) (n : Nat) :=
  withCarry a b d e (!(d && e)) n

theorem unedited (a b d e : Bool) (n : Nat) :
    actual a b d e n=obtainRow a b d e n := by
  simp [actual,withCarry]

theorem oneChange (a b d e : Bool) (n : Nat) :
    opposite a b d e n=Stream.flip (actual a b d e n) (↑(block n)+7) := by
  rw [unedited,opposite,withCarry,if_neg (by cases d <;> cases e <;> decide)]

theorem loaded (a b d e c : Bool) (n : Nat) :
    Tracks (withCarry a b d e c n) (↑(block n)+12) (input a b d e c) := by
  have u := physical a b d e (block n+1)
  rw [(cycleStart a b d e).repeatAt n 1,
    show (11:Int)+↑(block n+1:Nat)=↑(block n)+12 by omega] at u
  unfold withCarry input
  simp only
  split
  · exact u
  refine ⟨Stream.clearFlip u.1 (by omega),?_⟩
  intro j l
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  have r := u.2 j l
  change (update (code a b d e)).testBit j=obtainRow a b d e n _ at r
  rw [r,Stream.flip]
  by_cases z : j=5
  · subst j
    rw [if_pos (by omega)]
    simp
  rw [if_neg (by omega)]
  simp [z,Ne.symm z]

theorem gate (a b d e c : Bool) (n m : Nat) :
    let y := withCarry a b d e c n
    let s := (↑(block n+block m:Nat):Int)
    run y (block m) (s+7)=c ∧ run y (block m) (s+8)=(d ^^ e) ∧
    run y (block m+4) (s+3)=carry a b c ∧ run y (block m+5) (s+9)=sum a b c := by
  have p (t k : Nat) (l : k<14) : (advance (input a b d e c) t).testBit k=
      run (withCarry a b d e c n) (block m+t) (↑(block n+block m:Nat)+(12+↑t-↑k:Int)) := by
    have u := ((loaded a b d e c n).later (block m+t)).2 k l
    rw [(cycleInput a b d e c).repeatAt m t,
      show ↑(block n)+(12:Int)+↑(block m+t:Nat)-↑k=
        ↑(block n+block m:Nat)+(12+↑t-↑k:Int) by omega] at u
    exact u
  have low : ∀ a b d e c : Bool,(input a b d e c).testBit 5=c ∧
      (input a b d e c).testBit 4=(d ^^ e) := by decide +kernel
  have r : (advance (input a b d e c) 0).testBit 5=c ∧
      (advance (input a b d e c) 0).testBit 4=(d ^^ e) ∧
      Higher a b c (input a b d e c) := ⟨(low _ _ _ _ _).1,(low _ _ _ _ _).2,higher _ _ _ _ _⟩
  rw [Higher,p 0 5 (by decide),p 0 4 (by decide),p 4 13 (by decide),p 5 8 (by decide)] at r
  exact r

theorem sensitivity (a b d e : Bool) (n m : Nat) :
    let y := actual a b d e n
    let z := opposite a b d e n
    let s := (↑(block n+block m:Nat):Int)
    (run y (block m+4) (s+3)≠run z (block m+4) (s+3) ↔ a≠b) ∧
      run y (block m+5) (s+9)≠run z (block m+5) (s+9) := by
  obtain ⟨_,_,u,v⟩ := gate a b d e (d && e) n m
  obtain ⟨_,_,p,q⟩ := gate a b d e (!(d && e)) n m
  dsimp only [actual,opposite]
  rw [u,v,p,q]
  exact (show ∀ x y c : Bool,(carry x y c≠carry x y (!c) ↔ x≠y) ∧
    sum x y c≠sum x y (!c) by decide +kernel) _ _ _

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
