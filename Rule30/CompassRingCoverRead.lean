import Rule30.CompassRingCover

/-!
Interpret the packed certificate on the ordinary, unmodified Ring
orbit. The five observations use either one common tick or one
common absolute site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Cover
open Center.Masks (repeatBlock repeat_bit zeroes_bit)
open Plan.Packed (ones update)
open Packet (Has evolve)
open HeadPilot (seed live)

def emptyRow := code.row []

theorem board : emptyRow=Ruler.frame seed 417 := by
  rw [emptyRow,encoded,row,live,show 32*launch 0 []+1=417 by rfl]

theorem sourceBits : Has seed (-1800) 4200 source := by
  intro i hi
  rw [source,Nat.testBit_shiftLeft]
  by_cases a : i<1800
  · rw [decide_eq_false (by omega),Bool.false_and,HeadPilot.seed,if_pos (by omega)]
  rw [decide_eq_true (by omega),Bool.true_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    HeadPilot.seed,if_neg (by omega)]
  by_cases b : i<1807
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,if_pos (by omega),
      show (-1800+(↑i:Int)).toNat=i-1800 by omega]
  rw [Nat.testBit_lt_two_pow (show 5<2^(i-1800) by
      exact Nat.lt_of_lt_of_le (show 5<2^3 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))),
    Bool.false_or,decide_eq_true (by omega),Bool.true_and,repeat_bit,
    decide_eq_true (by omega),Bool.true_and,if_neg (by omega),HeadPilot.tail,
    show (((-1800:Int)+↑i-7)%143).toNat=(i-1800-7)%143 by omega]
  rfl

theorem startBits : Has emptyRow (-1800) 3366 start := by
  intro i hi
  rw [board,Ruler.frame,start,sourceBits.after (m:=3366) 417 (by decide) i hi]
  congr 1
  omega

def Occurs (temporal : Bool) (i : Int) (p : Nat → Bool) (t : Nat) :=
  ∀ k<5, run emptyRow (t+dt temporal k) (i+↑(dx temporal k))=p k

def Packed (x t : Nat) :=
  Has (run emptyRow t) (-1800+↑t) (3366-2*t) x

variable {x t n i p k : Nat} {a : Bool}

private theorem query (h : Packed x t) (ht : t<512) (hi : i<2048)
    (hp : p<32) (hk : k<5) :
    (test a x t k).testBit (2048*p+i)=true ↔
      run emptyRow (t+dt a k) (-1097+↑i+↑(dx a k))=p.testBit k := by
  have e : (2048*p+i).testBit (11+k)=p.testBit k := by
    rw [←Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
      show (2048*p+i)/2^11=p by omega]
  have d : dt a k<5 := by unfold dt; split <;> omega
  have g : dx a k<5 := by unfold dx; split <;> omega
  have u : (evolve x (dt a k)).testBit (703-t-dt a k+dx a k+i)=
      run emptyRow (t+dt a k) (-1097+↑i+↑(dx a k)) := by
    rw [run_add,Has.after h (m:=2756-t) (dt a k) (by omega) _ (by omega)]
    congr 1
    omega
  rw [test,Nat.testBit_xor,repeat_bit,decide_eq_true (by omega),Bool.true_and,
    show (2048*p+i)%2048=i by omega,Nat.testBit_shiftRight,u,
    zeroes_bit (by omega) (by omega),e]
  exact (show ∀ b c : Bool, (b ^^ !c)=true ↔ b=c by decide) _ _

private theorem allBits (h : Packed x t) (ht : t<512) (hi : i<2048)
    (hp : p<32) (le : n≤5) (yes : (check a x t n).testBit (2048*p+i)=true) :
    ∀ k<n, run emptyRow (t+dt a k) (-1097+↑i+↑(dx a k))=p.testBit k := by
  induction n with
  | zero => intro k l; omega
  | succ n ih =>
    rw [check,Nat.testBit_and,Bool.and_eq_true] at yes
    intro k l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with b|b
    · subst k
      exact (query h ht hi hp (by omega)).mp yes.2
    exact ih (by omega) yes.1 _ b

private theorem search (h : Packed x t) (le : t+n≤512) (hi : i<2048)
    (hp : p<32) (yes : (seen a x t n).testBit (2048*p+i)=true) :
    ∃ u<512, Occurs a (-1097+↑i) (p.testBit) u := by
  induction n generalizing x t with
  | zero => simp [seen] at yes
  | succ n ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at yes
    rcases yes with b|b
    · exact ⟨_,by omega,allBits h (by omega) hi hp (Nat.le_refl _) b⟩
    apply ih (t:=t+1) _ (by omega) b
    rw [Packed,run,show -1800+↑(t+1:Nat)= -1800+↑t+↑(1:Nat) by omega]
    exact Has.after h (m:=3366-2*(t+1)) 1 (by omega)

theorem middle (a : Bool) (i : Int) (lo : -1097≤i) (hi : i≤950) (p : Nat) (hp : p<32) :
    ∃ t<512, Occurs a i p.testBit t := by
  let j := (i+1097).toNat
  have l : j<2048 := by unfold j; omega
  have g : Packed start 0 := by simpa [Packed,run] using startBits
  have u : seen a start 0 512=ones 65536 := by cases a; exact space; exact time
  rw [show i= -1097+↑j by unfold j; omega]
  apply search g (n:=512) (by decide) l hp
  rw [u,Plan.Packed.ones_bit,decide_eq_true (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Ring.Cover
