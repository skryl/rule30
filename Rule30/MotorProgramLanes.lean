import Rule30.MotorProgramData

/-! Run all 256 programs in parallel, with one lane per truth mask.
The prefix length in Fits decreases by exactly twelve per pass, so the
proof does not rely on any contents beyond the known cells. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
open Plan.Packed

set_option exponentiation.threshold 1024

def Fits (m : Mask) (n z w : Nat) :=
  ∀ i<n, bit 256 z i m.val = w.testBit i

def paint (r a b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let col := (if a.testBit k then r else 0) ||| (if b.testBit k then r ^^^ ones 256 else 0)
    join 256 k (paint r a b k) col

def solid (a n : Nat) := paint 0 a a n
def target (j : Input) := pack (fun v => v.testBit j.val) 256
def stamp (j : Input) :=
  join 256 210 (solid (load constant) 210)
    (join 256 13 planes (solid (2*j.val+16) 576))

variable {m : Mask} {j : Input} {n z w r a b k i t : Nat}

theorem target_bit (m : Mask) (j : Input) :
    (target j).testBit m.val = answer m j := by
  rw [target,pack_bit,decide_eq_true m.isLt,Bool.true_and,answer]

theorem paint_bit (m : Mask) (hi : i<n) :
    bit 256 (paint r a b n) i m.val =
      (if r.testBit m.val then a else b).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [paint]
    by_cases h : i<n
    · rw [join_left m.isLt h]
      exact ih h
    rw [show i=n by omega,join_right (by omega),Nat.sub_self]
    cases ea : a.testBit n <;> cases eb : b.testBit n <;> cases er : r.testBit m.val <;>
      simp [bit,Nat.testBit_or,Nat.testBit_xor,ea,eb,er,m.isLt]

theorem solid_bit (m : Mask) (hi : i<n) :
    bit 256 (solid a n) i m.val = a.testBit i := by
  rw [solid,paint_bit m hi,ite_self]

theorem initial (m : Mask) (j : Input) (u : Nat) :
    Fits m 799 (stamp j) (load (input m j u)) := by
  intro i hi
  rw [stamp]
  by_cases l : i<210
  · rw [join_left m.isLt l,solid_bit m l,mod_bits (low m j u) l]
  rw [join_right (by omega)]
  by_cases p : i<223
  · have t : i-210<13 := by omega
    have h := congrArg (fun a => Nat.testBit a (i-210)) (program_part m j u)
    simp only [Nat.testBit_mod_two_pow,decide_eq_true t,Bool.true_and,
      Nat.testBit_shiftRight,show 210+(i-210)=i by omega] at h
    rw [join_left m.isLt t,h,program,pack_bit,decide_eq_true t,Bool.true_and]
  have t : i-223<576 := by omega
  have h := congrArg (fun a => Nat.testBit a (i-223)) (upper_part m j u)
  simp only [Nat.testBit_mod_two_pow,decide_eq_true t,Bool.true_and,
    Nat.testBit_shiftRight,show 223+(i-223)=i by omega] at h
  rw [join_right (by omega),show i-210-13=i-223 by omega,solid_bit m t,h]

def evolve256 (z : Nat) : Nat → Nat
  | 0 => z
  | s+1 => evolve256 (update 256 z) s

def moveWord (z : Nat) := evolve256 (join 256 10 (solid 681 10) z) 11

def after (z : Nat) : Nat → Nat
  | 0 => z
  | s+1 => after (moveWord z) s

theorem Fits.evolve (h : Fits m (n+2*t) z w) :
    Fits m n (evolve256 z t) (Packet.evolve w t) := by
  induction t generalizing z w with
  | zero => exact h
  | succ t ih =>
    rw [evolve256,Packet.evolve]
    apply ih
    intro i hi
    rw [update_bit,h _ (by omega),h _ (by omega),h _ (by omega)]
    simpa [bit] using (update_bit (L:=1) (i:=i) (j:=0) w).symm

theorem Fits.advance (h : Fits m (n+12) z w) :
    Fits m n (moveWord z) (Motor.advance w) := by
  apply Fits.evolve
  intro i hi
  by_cases l : i<10
  · rw [join_left m.isLt l,solid_bit m l]
    simpa [bit] using (join_left (L:=1) (x:=681) (y:=w) (j:=0) (by decide) l).symm
  rw [join_right (by omega),h _ (by omega)]
  simpa [bit] using
    (join_right (L:=1) (x:=681) (y:=w) (j:=0) (n:=10) (i:=i) (by omega)).symm

theorem Fits.trim (h : Fits m n z w) (le : k≤n) : Fits m k z w :=
  fun i hi => h i (by omega)

def portion (z k n : Nat) := (z >>> (256*k)) &&& ones (256*n)

theorem portion_bit (m : Mask) (lt : i<n) :
    bit 256 (portion z k n) i m.val = bit 256 z (k+i) m.val := by
  have fit : 256*i+m.val<256*n := by omega
  simp only [portion,bit,Nat.testBit_and,ones_bit,Nat.testBit_shiftRight,
    decide_eq_true fit,Bool.and_true,Nat.mul_add,Nat.add_assoc]

theorem Fits.block (h : Fits m t z w) (le : k+n≤t)
    (e : portion z k n=paint r a b n) :
    (w >>> k)%2^n = (if r.testBit m.val then a else b)%2^n := by
  apply bits_mod
  intro i hi
  rw [Nat.testBit_shiftRight,←h _ (by omega),←portion_bit m hi,e,paint_bit m hi]

theorem Fits.uniform (h : Fits m t z w) (le : k+n≤t)
    (e : portion z k n=solid a n) :
    (w >>> k)%2^n = a%2^n := by
  simpa using h.block (r:=0) (a:=a) (b:=a) le e

theorem Fits.edit (h : Fits m n z w) (i : Nat) :
    Fits m n (z ^^^ (ones 256 <<< (256*i))) (change true i w) := by
  intro q hq
  have data := h q hq
  unfold bit at data ⊢
  rw [Nat.testBit_xor,data,Nat.testBit_shiftLeft,ones_bit,change,if_pos rfl,
    Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
