import Rule30.FrontTable
import Rule30.FreshDemo

/-!
At tick 1950 both the original row and the one-bit diagnostic enter
the traveling front. Their front positions are 19 sites apart.
-/
namespace Rule30.Rotor.Front
open Ruler
set_option exponentiation.threshold 5000

def base := frame start 1950
def second := Fresh.alternate start (-17) 9 1950
def shift (x : Row) (d : Int) : Row := fun j => x (j+d)

def Live (y : Row) := Bond init base y (-2417)

theorem packed : Packed start (-4750) stock := by
  intro k
  by_cases small : k<4750
  · rw [start,if_pos (by omega),ground,pattern,show ((-4750+(k:Int))%19).toNat=k%19 by omega]
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases l : k<19
      · exact (show ∀ i : Fin 19, drive.testBit (i.val%19)=stock.testBit i.val by decide +kernel) ⟨k,l⟩
      have r := congrArg (fun w : Nat => w.testBit k)
        (show stock=((drive ||| (stock <<< 19)) &&& mask 4750) by decide +kernel)
      dsimp only at r
      rw [Nat.testBit_and,show mask 4750=Rule30.Plan.Packed.ones _ by rfl,
        Rule30.Plan.Packed.ones_bit,decide_eq_true small,Bool.and_true,Nat.testBit_or,
        Nat.testBit_shiftLeft,decide_eq_true (show k≥19 by omega),Bool.true_and,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show drive<2^19 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or] at r
      rw [r,← ih _ (by omega) (by omega),show (k-19)%19=k%19 by omega]
  rw [start,if_neg (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show stock<2^4750 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

def copyWord := (evolve stock 9) ^^^ (1 <<< 4733)

theorem altered : Packed (Fresh.restoreOne start (-17) 9) (-4750) copyWord := by
  intro k
  rw [Fresh.restoreOne,copyWord,Nat.testBit_xor]
  have a := packed.after 9 k
  by_cases q : k=4733
  · subst k
    rw [if_pos (by decide),← a]
    have z : frame ground 9 (-17)≠frame start 9 (-17) := Ne.symm Fresh.Demo.received.changed
    change frame ground 9 (-17)=(frame start 9 (-17) ^^ true)
    exact (show ∀ u v : Bool, u≠v → u=(v ^^ true) by decide) _ _ z
  have z : (1 <<< 4733 : Nat).testBit k=false := by
    by_cases l : k<4733
    · rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]
    exact Nat.testBit_lt_two_pow (by rw [Nat.shiftLeft_eq,Nat.one_mul]
                                     exact Nat.pow_lt_pow_of_lt (by decide) (by omega))
  rw [if_neg (by omega),z,Bool.xor_false,a]

theorem initial : Packed base (-4750) (evolve stock 1950) := packed.after _

theorem other : Packed second (-4750) (evolve copyWord 1941) := altered.after _

private theorem far_second (j : Int) (e : j< -3900) :
    second j=frame ground 1950 j := by
  have a : second j=frame (frame start 9) 1941 j := by
    apply light_cone
    intro k _ h
    exact if_neg (by omega)
  rw [a,← add]
  exact before (by omega)

private theorem forms (j : Int) : frame ground 1950 j=ground (j+150) ∧
    frame ground 2340 (j-486)=ground (j+150) ∧
    frame ground 1950 (j+19)=ground (j+150) := by
  rw [show 1950=195*10 by rfl,show 2340=195*12 by rfl,shifts,shifts,shifts]
  unfold ground pattern
  rw [show (j-486+15*↑(12:Nat))%19=(j+150)%19 by omega,
      show (j+19+15*↑(10:Nat))%19=(j+150)%19 by omega]
  exact ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem tested :
    ((evolve stock 1950 >>> 486) &&& mask 1847)=(evolve stock 2340 &&& mask 1847) ∧
    (evolve stock 1950 &&& mask 2333)=((evolve copyWord 1941 >>> 19) &&& mask 2333) ∧
    ((evolve stock 1950 >>> 2333) &&& mask init.width)=init.word 25 ∧
    ((evolve copyWord 1941 >>> 2352) &&& mask init.width)=init.word 60 := by
  decide +kernel

theorem returns (j : Int) (e : j< -2417) :
    base j=frame base 390 (j-486) := by
  rw [base,← add,show 1950+390=2340 by rfl]
  by_cases low : j< -4264
  · rw [before (by omega),before (by omega),(forms j).1,(forms j).2.1]
  let i := (j+4264).toNat
  have q := congrArg (fun n : Nat => n.testBit i) tested.1
  dsimp only at q
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,show mask 1847=Rule30.Plan.Packed.ones _ by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true (show i<1847 by unfold i;omega),Bool.and_true,
    Bool.and_true,← packed.after _ _,← packed.after _ _,
    show -4750+↑(486+i:Nat)=j by unfold i;omega,show -4750+↑i=j-486 by unfold i;omega] at q
  exact q

theorem shifted (j : Int) (e : j< -2417) :
    base j=second (j+19) := by
  by_cases low : j< -4750
  · rw [base,before (by omega),far_second _ (by omega),(forms j).1,(forms j).2.2]
  let i := (j+4750).toNat
  have q := congrArg (fun n : Nat => n.testBit i) tested.2.1
  dsimp only at q
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,show mask 2333=Rule30.Plan.Packed.ones _ by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true (show i<2333 by unfold i;omega),Bool.and_true,
    Bool.and_true,← initial _,← other _,
    show -4750+↑(19+i:Nat)=j+19 by unfold i;omega,show -4750+↑i=j by unfold i;omega] at q
  exact q

theorem legal : Live base := by
  have h : Guard init base (-2417) := by
    refine ⟨25,by decide,?_⟩
    intro k hk
    rw [← tested.2.2.1,Nat.testBit_and,Nat.testBit_shiftRight,
      show mask init.width=Rule30.Plan.Packed.ones _ by rfl,Rule30.Plan.Packed.ones_bit,
      decide_eq_true hk,Bool.and_true,← initial _,
      show -4750+↑(2333+k:Nat)= (-2417:Int)+k by omega]
  exact ⟨fun _ _ => rfl,h,h⟩

theorem legal_second : Live (shift second 19) := by
  refine ⟨shifted,legal.2.1,60,by decide,?_⟩
  intro k hk
  rw [shift,← tested.2.2.2,Nat.testBit_and,Nat.testBit_shiftRight,
    show mask init.width=Rule30.Plan.Packed.ones _ by rfl,Rule30.Plan.Packed.ones_bit,
    decide_eq_true hk,Bool.and_true,← other _,
    show -4750+↑(2352+k:Nat)= (-2417:Int)+k+19 by omega]

end Rule30.Rotor.Front
