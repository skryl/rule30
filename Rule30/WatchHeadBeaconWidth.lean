import Rule30.WatchHeadBeaconKey

/-!
The width, measured at a launch, contains an isolated padding bit.
The second one from the low end marks the first live symbol. The
top one marks the terminal. Both positions are usable without
the strobe period, the length of the active word or a phase index.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open HeadRom (Deck body launch scale)

def ruler (x : Row) (B : Nat) := Span.width x B/2
def origin (z : Word) (j : Nat) := 4*index z+5+5*j
def fields (o r : Nat) (w : Word) := 2^r*(body w+1)+2^o

def firstOne (n : Nat) := Odometer.first n.testBit n.log2
def secondOne (n : Nat) :=
  Odometer.first (fun i => decide (firstOne n<i) && n.testBit i) n.log2

theorem padding (z : Word) (j : Nat) : order z.length<origin z j := by
  have := padded z
  unfold origin
  omega

theorem measured (z : Word) (d : Deck) (s : Nat) {B : Nat} (h : Span.covers (live z d s) B) :
    ruler (live z d s) B=period z*s+half z.length := by
  have e := edge z (HeadEmitter.seed false d) (period z*s+1)
  have g : tip z (period z*s+1)= -↑(2*(period z*s+half z.length):Nat)-2 :=
    by unfold tip gap;omega
  rw [g] at e
  rw [ruler,Span.measure h e];omega

theorem unit (z : Word) (j : Nat) : period z*scale j=2^origin z j := by
  rw [period,power,scale,←Nat.pow_add];rfl

theorem shape (z : Word) (d : Deck) (j : Nat) (w : Word) {B : Nat}
    (h : Span.covers (row z d j w) B) :
    ruler (row z d j w) B=fields (order z.length) (origin z j) w := by
  rw [row,measured _ _ _ h,launch,←Nat.mul_assoc,unit];rfl

theorem extent (w : Word) :
    14*scale w.length≤body w ∧ body w+1≤15*scale w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have a := HeadRom.digits b w.head?
    rw [List.length_cons,HeadRom.grow,body]
    omega

theorem ceiling {o r : Nat} (a : o<r) (w : Word) :
    (fields o r w).log2=r+5*w.length+3 := by
  have h := extent w
  have p : 2^o<2^r := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr a
  have e : 2^(r+5*w.length+3)=2^r*(scale w.length*8) := by
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    rfl
  have lo : 2^(r+5*w.length+3)≤fields o r w := by
    rw [e,fields]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have hi : fields o r w<2^(r+5*w.length+3+1) := by
    rw [Nat.pow_succ,e,fields]
    have g : 2^r*(body w+1)+2^r≤2^r*(scale w.length*8)*2 := by
      rw [←Nat.mul_succ,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have := HeadRom.positive w.length
      omega
    omega
  have q : fields o r w≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt q).mpr hi)) ((Nat.le_log2 q).mpr lo)

theorem under {o r : Nat} (a : o<r) (w : Word) (i : Nat) (h : i<r) :
    (fields o r w).testBit i=decide (o=i) := by
  rw [fields,Nat.testBit_two_pow_mul_add _ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr a),
    if_pos h,Nat.testBit_two_pow]

theorem above {o r : Nat} (a : o<r) (w : Word) (k : Nat) :
    (fields o r w).testBit (r+k)=(body w+1).testBit k := by
  rw [fields,Nat.testBit_two_pow_mul_add _ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr a),
    if_neg (by omega),Nat.add_sub_cancel_left]

theorem oddBody (w : Word) : (body w+1).testBit 0=true := by
  have := (HeadRom.bounds w).2.1
  rw [Nat.testBit_zero]
  simp;omega

theorem startBit {o r : Nat} (a : o<r) (w : Word) :
    (fields o r w).testBit r=true := (above a w 0).trans (oddBody w)

theorem begins {o r : Nat} (a : o<r) (w : Word) :
    firstOne (fields o r w)=o := by
  rw [firstOne,ceiling a]
  apply Tally.found (by omega)
  · rw [under a w _ a,decide_eq_true rfl]
  intro i b
  rw [under a w _ (by omega),decide_eq_false (by omega)]

theorem second {o r : Nat} (a : o<r) (w : Word) :
    secondOne (fields o r w)=r := by
  rw [secondOne,begins a,ceiling a]
  apply Tally.found (by omega)
  · simp [a,startBit a]
  intro i b
  dsimp only
  rw [under a w _ b]
  simp;omega

end Rule30.HeadBeacon
