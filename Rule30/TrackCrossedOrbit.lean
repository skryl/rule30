import Rule30.TrackCrossedGate

/-! The packed calculation is a statement about ordinary Rule 30.
Absolute locations at tick t are given by subtracting t from
the coordinates of these translated rows. -/
namespace Rule30.TrackCrossed
open TrackBrake (Holds digit view)
set_option Elab.async false
set_option exponentiation.threshold 5000
set_option maxHeartbeats 2000000

def touch (x : Row) (a b : Mode) (n z : Nat) (j : Int) :=
  x j ^^ ((decide (a.val=n) && decide (j=z)) ||
          (decide (b.val=n) && decide (j=↑(z+833:Nat))))

def written (x : Row) (a b : Mode) := touch (view x 239) a b 2 801
def copied (x : Row) (a b : Mode) := touch (view (written x a b) 20) a b 3 822
def held (x : Row) (a b : Mode) := touch (view (copied x a b) 25) a b 4 872
def received (x : Row) (a b : Mode) := view (held x a b) 868

def middle (x : Row) (z : Int) := (x (z+21),x (z+22),x (z+81),x (z+82))
def output (x : Row) := (x 1530,x 1742,x 2251,x 2463)

variable {x : Row} {u : Nat} {a b : Mode}

theorem move (g : Holds x 2464 u) (t : Nat) :
    Holds (view x t) 2464 (TrackBrake.iterate u t) := by
  intro j v
  rw [g.after t _ v,digit,digit,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and]

theorem corrected (g : Holds x 2464 u) (a b : Mode) (n z : Nat) :
    Holds (touch x a b n z) 2464 (u ^^^ cut a b n z) := by
  intro j l
  rw [touch,g _ l,digit,digit]
  by_cases m : 0≤j
  · rw [if_pos m,if_pos m,Nat.testBit_xor,cut,Nat.testBit_or]
    by_cases r : a.val=n <;> by_cases s : b.val=n <;>
      simp only [r,s,↓reduceIte,decide_true,decide_false,Bool.false_and,Bool.true_and,
        Nat.testBit_two_pow,Nat.zero_testBit,
        show z=j.toNat ↔ j=z by omega,show z+833=j.toNat ↔ j=↑(z+833:Nat) by omega]
  rw [if_neg m,if_neg m,decide_eq_false (by omega : ¬j=z),
    decide_eq_false (by omega : ¬j=↑(z+833:Nat)),Bool.and_false,Bool.and_false]
  rfl

theorem evolutions (g : Holds x 2464 (patch (letter a) (letter b))) :
    Holds (written x a b) 2464 (atY a b) ∧ Holds (copied x a b) 2464 (atX a b) ∧
    Holds (held x a b) 2464 (stored a b) ∧ Holds (received x a b) 2464 (last a b) := by
  have w := corrected (move g 239) a b 2 801
  have c := corrected (move w 20) a b 3 822
  have h := corrected (move c 25) a b 4 872
  exact ⟨w,c,h,move h 868⟩

theorem earlier (g : Holds x 2464 u) (z : Nat) (l : z≤1623) :
    TrackFork.pins x z=fields u z := by
  rw [TrackFork.pins,g _ (by omega),g _ (by omega),g _ (by omega),g _ (by omega),g _ (by omega)]
  simp [digit,fields,Int.toNat_add] <;> omega

theorem later (g : Holds x 2464 u) (z : Nat) (l : z≤1623) :
    middle x z=tags u z := by
  rw [middle,g _ (by omega),g _ (by omega),g _ (by omega),g _ (by omega)]
  simp [digit,tags,Int.toNat_add] <;> omega

theorem arriving (g : Holds x 2464 u) : output x=pair u := by
  rw [output,g 1530 (by decide),g 1742 (by decide),
    g 2251 (by decide),g 2463 (by decide)]
  rfl

theorem contacts (g : Holds x 2464 (patch (letter a) (letter b))) :
    TrackFork.pins (written x a b) 790=genY a ∧ TrackFork.pins (written x a b) 1623=genY b ∧
    TrackFork.pins (copied x a b) 790=genX a ∧ TrackFork.pins (copied x a b) 1623=genX b ∧
    middle (held x a b) 790=genStored a ∧ middle (held x a b) 1623=genStored b ∧
    output (received x a b)=genLast a b := by
  obtain ⟨w,c,h,r⟩ := evolutions g
  obtain ⟨p,q,s,t,u,v⟩ := generated a b
  exact ⟨(earlier w 790 (by decide)).trans p,(earlier w 1623 (by decide)).trans q,
    (earlier c 790 (by decide)).trans s,(earlier c 1623 (by decide)).trans t,
    (later h 790 (by decide)).trans u,(later h 1623 (by decide)).trans v,
    (arriving r).trans (joint _ _)⟩

theorem intact (x : Row) (a b : Bool) (n z : Nat) (l : 2≤n) :
    touch x (ordinary a) (ordinary b) n z=x := by
  have g (u : Bool) : (ordinary u).val≠n := by
    cases u <;> simp [ordinary] <;> omega
  funext j
  simp [touch,g]

theorem unedited (x : Row) (a b : Bool) :
    held x (ordinary a) (ordinary b)=view x 284 ∧
    received x (ordinary a) (ordinary b)=view x 1152 := by
  unfold received held copied written
  rw [intact _ _ _ 2 _ (by decide),intact _ _ _ 3 _ (by decide),
    intact _ _ _ 4 _ (by decide),←TrackBrake.again,←TrackBrake.again,←TrackBrake.again]
  exact ⟨rfl,rfl⟩

end Rule30.TrackCrossed
