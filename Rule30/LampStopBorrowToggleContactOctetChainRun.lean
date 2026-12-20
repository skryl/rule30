import Rule30.LampStopBorrowToggleContactOctetChain

/-!
Read one lane of the packed transition. The two guard bits ensure
that the shift operations never read data from the adjacent lane.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000

def Match (x : Row) (j : Int) (r z : Nat) :=
  ∀i,i<57 → z.testBit (59*r+i)=x (j-201+↑i)

variable {x : Row} {j : Int} {n i r z c k t : Nat} {v b d : Bool}
  {q : Data} {s u : Acc}

theorem packedBit (f : Nat → Nat) (n r : Nat) (l : i<59) :
    (pack f n).testBit (59*r+i)=(decide (r<n) && (f r).testBit i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    by_cases a : r<n
    · rw [decide_eq_false (show ¬59*r+i≥59*n by omega)]
      simp [a,show r<n+1 by omega]
    by_cases g : r=n
    · subst r
      simp [l,Nat.add_sub_cancel_left]
    rw [decide_eq_false (show ¬59*r+i-59*n<59 by omega)]
    simp [a,show ¬r<n+1 by omega]

theorem maskBit (a : r<128) (l : i<59) :
    mask.testBit (59*r+i)=decide (i<57) := by
  rw [mask,packedBit _ _ _ l,Nat.testBit_two_pow_sub_one]
  simp [a]

theorem blockBit (a : r<128) (l : i<57) (k : Nat) :
    (block b d k).testBit (59*r+i)=(track b d k r).testBit i := by
  rw [block,packedBit _ _ _ (show i<59 by omega)]
  simp [a]

theorem Match.feed (h : Match x j r z) (a : r<128)
    (p : Has x (j-144) 2 c) (l : i<59) :
    (Chain.feed z c).testBit (59*r+i)=x (j-201+↑i) := by
  rw [Chain.feed,Nat.testBit_or,Nat.testBit_and,maskBit a l,
    packedBit _ _ _ l,Nat.testBit_shiftLeft]
  by_cases w : i<57
  · simp only [h i w,w,show ¬i≥57 by omega,decide_false,decide_true,
      Bool.and_true,Bool.false_and,Bool.and_false,Bool.or_false]
  rw [p (i-57) (by omega),show j-144+↑(i-57)=j-201+↑i by omega]
  simp [w,a,show i≥57 by omega]

theorem Match.step (h : Match x j r z) (a : r<128) (p : Has x (j-144) 2 c) :
    Match (frame x 1) j r (Chain.step z c) := by
  intro i l
  rw [Chain.step,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,maskBit a (by omega)]
  rw [show 1+(59*r+i)=59*r+(i+1) by omega,show 2+(59*r+i)=59*r+(i+2) by omega,
    h.feed a p (by omega),h.feed a p (by omega),h.feed a p (by omega)]
  rw [decide_eq_true l,Bool.and_true,HiddenTile.advance x 0,Ruler.origin,localRule,
    show j-201+↑(i+1)=j-201+↑i+1 by omega,
    show j-201+↑(i+2)=j-201+↑i+2 by omega]

theorem Match.go (h : Sweep x j) (a : r<128) (e : k<128) (u : t≤96)
    (p : Match (frame x (96*k)) j r z) :
    Match (frame x (96*k+t)) j r (roll z t) := by
  induction t with
  | zero => rw [roll,Nat.add_zero];exact p
  | succ t ih =>
    have w := h (96*k+t) (by omega)
    rw [clock,show (6+(96*k+t))%96=(6+t)%96 by omega] at w
    rw [roll,←Nat.add_assoc,Ruler.add x (96*k+t)]
    exact (ih (by omega)).step a w

theorem walk (h : Sweep x j) (a : r<128) (p : Match x j r (block b d 0)) (l : k≤128) :
    Match (frame x (96*k)) j r (block b d k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact p
  | succ k ih =>
    rw [←show roll (block b d k) 96=block b d (k+1) from clocks b d ⟨k,by omega⟩,Nat.mul_succ]
    exact Match.go h a (by omega) (by decide) (ih (by omega))

theorem write (h : Sweep x j) (p : Has x (j-201) 57 (code b d q s u)) :
    Has (frame x 12288) (j-201) 57 (code b d (advance b d q) (execute b d q s) (apply (route b d q s) u)) := by
  obtain ⟨a,e,f⟩ := aligned b d q s u
  have g : Match x j (index q s u) (block b d 0) := by
    intro i l
    rw [blockBit a l,e]
    exact p i l
  intro i l
  have k := walk h a g (k:=128) (by decide) i l
  rw [blockBit a l,f] at k
  exact k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
