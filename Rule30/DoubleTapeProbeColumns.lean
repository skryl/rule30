import Rule30.DoubleTapeProbeRipple
import Rule30.TransitFilmPass

/-! The unmarked clock on rays −17 through 10. Check 827392
ticks at once, with time increasing in the bit index. The XOR
prefix sums are only candidates. The certificate checks the
ordinary Rule 30 equations including the period wrap. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Columns
open Ruler
open Plan.Packed (pack pack_bit ones join)
open Transit.Film (roll roll_bit)
set_option Elab.async false

private def copies (j : Int) : Nat → Nat
  | 0 => pack (fun t => stock t j) 101
  | n+1 =>
    let a := copies j n
    join 1 (101*2^n) a a

private theorem copies.read (j : Int) (n t : Nat) (lt : t<101*2^n) :
    (copies j n).testBit t=stock t j := by
  induction n generalizing t with
  | zero =>
    rw [copies,pack_bit,decide_eq_true (by simpa using lt),Bool.true_and]
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at lt
    rw [copies,join,Nat.one_mul,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
      Plan.Packed.ones_bit]
    by_cases h : t<101*2^n
    · rw [decide_eq_true h,decide_eq_false (by omega),Bool.false_and,Bool.or_false,
        Bool.and_true,ih _ h]
    rw [decide_eq_false h,decide_eq_true (by omega),Bool.true_and,Bool.and_false,
      Bool.false_or,ih _ (by omega),stock,stock]
    exact bit.same (by omega)

private def span := 101*2^13
private def start (i : Nat) :=
  if i<13 then (header false).testBit (12-i) else decide (i<17)
private def col : Nat → Nat
  | 0 => copies (-4) 13
  | 1 => copies (-5) 13
  | i+2 => Queue.Alarm.integrate (ones span)
      (((col (i+1) ||| col i) <<< 1) ||| (start i).toNat) 20

private def check (i : Nat) :=
  ((col (i+2)).testBit 0 == start i) &&
    (roll span 1 (col (i+2)) == (col (i+2) ^^^ (col (i+1) ||| col i)))

def opening (i : Fin 7) := [6,8,14,16,22,30,32][i.val]!
def word (i : Fin 7) := [31320,30773,31355,30723,31322,31353,30721][i.val]!

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem certified :
    (∀ i : Fin 28, check i.val=true) ∧
    (∀ i : Fin 7, ∀ j : Fin 15,
      (col (29-j.val)).testBit (duration (opening i)%span)=(word i).testBit j.val) := by
  decide +kernel

private theorem top (t k : Nat) (h : k<2) :
    frame zero t (12-(k:Int))=(col k).testBit (t%span) := by
  have eq (j : Int) (lo : 11≤j) : zero j=shift (stock 0) (-16) j := by
    rw [zero,clearEast,if_neg (by omega),shift]
    rfl
  rw [Ruler.same eq _ _ (by omega),move,shift,DoubleTape.phase,Nat.zero_add]
  have q : t%span<101*2^13 := Nat.mod_lt _ (by decide)
  rcases show k=0 ∨ k=1 by omega with rfl|rfl
  · rw [col,copies.read _ _ _ q,stock,stock]
    exact bit.same (by unfold span;omega)
  rw [col,copies.read _ _ _ q,stock,stock]
  exact bit.same (by unfold span;omega)

private theorem beginAt (i : Nat) : zero (12-↑(i+2:Nat))=start i := by
  rw [start]
  split
  · rw [zero.east _ (by omega),seed,if_pos (by omega),
      show ((12:Int)-↑(i+2:Nat)+2).toNat=12-i by omega]
  by_cases lt : i<17
  · rw [zero,clearEast,if_pos (by omega),init,row,if_pos (by omega),if_neg (by omega)]
    exact (show ∀ u : Fin 17, 13≤u.val →
      (code false 0 false).testBit ((12:Int)-↑(u.val+2:Nat)+10).toNat=decide (u.val<17)
      by decide +kernel) ⟨i,lt⟩ (by dsimp;omega)
  rw [zero.edge.2 _ (by omega),decide_eq_false lt]

private theorem column (t k : Nat) (h : k<30) :
    frame zero t (12-(k:Int))=(col k).testBit (t%span) := by
  induction t generalizing k with
  | zero =>
    by_cases l : k<2
    · exact top _ _ l
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    have c := certified.1 ⟨i,by omega⟩
    simp only [check,Bool.and_eq_true,beq_iff_eq] at c
    rw [Nat.add_comm 2 i,Ruler.origin,Nat.zero_mod,beginAt,c.1]
  | succ t ih =>
    by_cases l : k<2
    · exact top _ _ l
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    have c := certified.1 ⟨i,by omega⟩
    simp only [check,Bool.and_eq_true,beq_iff_eq] at c
    rw [Nat.add_comm 2 i,Ruler.add,Rotor.tick,
      show (12:Int)-↑(i+2:Nat)+1=12-↑(i+1:Nat) by omega,
      show (12:Int)-↑(i+2:Nat)+2=12-↑i by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    have g := congrArg (fun v : Nat => v.testBit (t%span)) c.2
    dsimp only at g
    have p : 0<span := by decide
    rw [roll_bit p _ _ (Nat.mod_lt _ p),Nat.add_mod_mod,Nat.add_comm 1 t,
      Nat.testBit_xor,Nat.testBit_or] at g
    exact g.symm

theorem snapshot (i : Fin 7) :
    Fits (age (opening i)) (-17) 15 (word i) := by
  intro j hj
  rw [age,show (-17:Int)+↑j=12-↑(29-j:Nat) by omega,column _ _ (by omega)]
  exact certified.2 i ⟨j,hj⟩

/-- Reuse the checked columns for other phases of the same clock. -/
def read (a j : Nat) := (col (29-j)).testBit (duration a%span)

theorem read.correct (a j : Nat) (hj : j<15) :
    age a (-17+↑j)=read a j := by
  rw [age,show (-17:Int)+↑j=12-↑(29-j:Nat) by omega,column _ _ (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Columns
