import Rule30.CompassFourRead
import Rule30.QuickDecadeLogic

/-!
A single row runs the 512-tick controller and the 10-tick NAND
engine. The former uses rays 0 and above. The latter starts at
stationary site −1 with all 54 controller cells as its right word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed
open Counter (key)
open Ruler
open Quick.Decade (west east)

def start : State := ⟨true,false,true,true⟩
def literal := 0x1041231c433aa7
def base : Row := fun j => Quick.Decade.row literal (j+1)

def East (x : Row) := ∀ j≥54, x j=false
def West (x : Row) (a : Int) := ∀ i : Nat, x (a-i)=Quick.Decade.ground 0 i

private theorem content (i : Nat) : literal.testBit i=layout key start i := by
  by_cases hi : 54≤i
  · rw [layout.blank _ _ _ hi]
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show literal<2^54 by decide)
      (Nat.pow_le_pow_right (by decide) hi)
  have words : ∀ i : Fin 54, literal.testBit i.val=layout key start i.val :=
    by decide +kernel
  exact words ⟨i,by omega⟩

theorem ready : Ready base key start := by
  intro i
  rw [base,Quick.Decade.row,show (i:Int)+1=1+i by omega,east,content]

theorem base.east : East base := by
  intro j hj
  have h := ready j.toNat
  rw [layout.blank _ _ _ (by omega),Int.toNat_of_nonneg (by omega)] at h
  exact h

theorem base.west : West base (-1) := by
  intro i
  rw [base,Quick.Decade.row,show (-1:Int)-i+1= -↑i by omega,Quick.Decade.west]

theorem armed : Quick.Ready literal := by decide +kernel

theorem shifted (t : Nat) (j : Int) :
    run base t j=run (Quick.Decade.row literal) t (j+1) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    rw [show j-1+1=j+1-1 by omega]

theorem stable (t i : Nat) :
    run base t (-1-i)=Quick.Decade.ground t i := by
  rw [shifted,show t=10*(t/10)+t%10 by omega,Quick.Decade.phase armed _ _ (by omega),
    show (-1:Int)-i+1= -↑i by omega,west]
  simp only [Quick.Decade.ground,Quick.Decade.field,Nat.mod_mod,show (10*(t/10)+t%10)%10=t%10 by omega]

theorem nand (k : Nat) :
    let t := 10*(k+1)
    let r := Quick.nand (run base (t+1) 2) (run base (t+1) 3)
    run base (t+7) 1=r ∧ run base (t+8) 0=(!r) ∧ run base (t+8) 1=r := by
  dsimp only
  simp only [shifted]
  exact Quick.Decade.live armed k

theorem controller (n : Nat) : Ready (frame base (512*n)) key (orbit key start n) :=
  ready.forever n

theorem both (n : Nat) :
    Ready (frame base (2560*n)) key (orbit key start (5*n)) ∧
    run base (2560*n) (-1)=true := by
  constructor
  · rw [show 2560*n=512*(5*n) by omega]
    exact controller _
  rw [show (-1:Int)= -1-↑(0:Nat) by decide,stable,Quick.Decade.ground,Quick.Decade.field,
    show (2560*n)%10=0 by omega]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Four.Signed
