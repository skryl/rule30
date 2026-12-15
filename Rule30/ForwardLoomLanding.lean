import Rule30.ForwardLoomLatch
import Rule30.MotorLandingEncoding
import Rule30.Cascade

/-!
A physical write into the steering motor. The lower preparation uses
only the distance. It is common to all four choices of the two input
cells and to every possible continuation beyond them.
-/
namespace Rule30.ForwardLoom.Latch
open Ruler (frame)
open Quick.Seven.Library.Steer.Motor
open Signal (heard matchAt)
open Landing (anchor prelude Low Drive)

def ticks (n : Nat) := time n+1

theorem span (r : Int) (n : Nat) : far r n+3=r+2*↑(ticks n) := by
  unfold far ticks time
  omega

/-- Only the two displayed sites vary with the choices. The right half
can also be replaced arbitrarily after the data bit. -/
def patch (y : Row) (r : Int) (n : Nat) (a b : Bool) (w : Nat → Bool) : Row := fun i =>
  if i≤r then y i else
  if i=r+6 then a else
  if i<far r n then (22:Nat).testBit (i-r-1).toNat else
  if i<far r n+3 then (3:Nat).testBit (i-far r n).toNat else
  if i=far r n+3 then b else w (i-far r n-4).toNat

def idle (r : Int) (n : Nat) :=
  patch (fun _ => false) r n false false (fun _ => false)

variable {x y : Row} {r : Int} {n : Nat} {a b : Bool} {w : Nat → Bool}

theorem patched : Ready (patch y r n a b w) r n a b := by
  have e : r+7≤far r n := by unfold far;omega
  constructor
  · intro i hi
    rw [patch,if_neg (by omega)]
    by_cases f : i=5
    · rw [f,if_pos (by omega)]
      cases a <;> decide
    rw [if_neg (by omega),if_pos (by omega),show (r+1+↑i-r-1).toNat=i by omega]
    exact (show ∀ p : Bool, ∀ j : Fin 5,
      (22:Nat).testBit j.val=(socket p).testBit j.val by decide) a ⟨i,by omega⟩
  · intro i lo hi
    rw [patch,if_neg (by omega),if_neg (by omega),if_pos hi]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 22<2^5 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro i hi
  rw [patch,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases f : i=3
  · rw [f,if_neg (by omega),if_pos (by omega)]
    cases b <;> decide
  rw [if_pos (by omega),show (far r n+↑i-far r n).toNat=i by omega]
  exact (show ∀ p : Bool, ∀ j : Fin 3,
    (3:Nat).testBit j.val=(pulse p).testBit j.val by decide) b ⟨i,by omega⟩

theorem Ready.drive (h : Ready x r n a b) :
    Drive x (idle r n) r (time n) (result a b) := by
  have ref : Ready (idle r n) r n false false := patched
  obtain ⟨l,i,u⟩ := h.meet
  refine ⟨?_,l,i,by rw [u,Bool.or_true],ref.meet.1,ref.meet.2.1⟩
  intro t ht j lo hi
  rw [show j=r+1+↑(j-r-1).toNat by omega,h.before _ _ ht (by omega),
    ref.before _ _ ht (by omega)]

def seed (n : Nat) (a b : Bool) (w : Nat → Bool) :=
  let r := anchor (time n)
  patch (prelude (idle r n) r (time n)) r n a b w

theorem patch_low (y : Row) (r : Int) (n : Nat) (a b : Bool) (w : Nat → Bool) :
    ∀ i≤r, patch y r n a b w i=y i := by
  intro i hi
  rw [patch,if_pos hi]

theorem lower (n : Nat) (a b : Bool) (w : Nat → Bool) :
    Low (seed n a b w) (idle (anchor (time n)) n) (anchor (time n)) (time n) :=
  patch_low _ _ _ _ _ _

theorem ready (n : Nat) (a b : Bool) (w : Nat → Bool) :
    Ready (seed n a b w) (anchor (time n)) n a b := patched

theorem independent (n : Nat) (a b c d : Bool) (w : Nat → Bool)
    (i : Int) (p : i≠anchor (time n)+6) (q : i≠far (anchor (time n)) n+3) :
    seed n a b w i=seed n c d w i := by simp [seed,patch,if_neg p,if_neg q]

/-- Through the last tick before the write the target and all lower
rays have the same complete histories on all four inputs. -/
theorem history (n : Nat) (a b c d : Bool) (w v : Nat → Bool)
    (t : Nat) (ht : t<ticks n) (i : Int) (hi : i≤anchor (time n)) :
    frame (seed n a b w) t i=frame (seed n c d v) t i := by
  have e : t≤time n := by unfold ticks at ht;omega
  exact (Landing.same_low (lower n a b w) (ready n a b w).drive t e i hi).trans
    (Landing.same_low (lower n c d v) (ready n c d v).drive t e i hi).symm

theorem write (n : Nat) (a b : Bool) (w : Nat → Bool) :
    let x := seed n a b w
    let r := anchor (time n)
    frame x (time n) r=true ∧ frame x (ticks n) r=result a b ∧ frame x (ticks n) (r+1)=true :=
  Landing.write (lower n a b w) (ready n a b w).drive

theorem alarm (n : Nat) (a b : Bool) (w : Nat → Bool) :
    heard (seed n a b w) ↔ a=true ∧ b=false := by
  rw [Landing.detection (lower n a b w) (ready n a b w).drive (Landing.space _)]
  cases a <;> cases b <;> decide

theorem silent_before (n : Nat) (a b : Bool) (w : Nat → Bool)
    (t : Nat) (ht : t<ticks n) : ¬matchAt (seed n a b w) t :=
  Landing.quiet (lower n a b w) (Landing.space _) ht

def encode (n : Nat) (a b : Bool) (s : List Bool) :=
  Landing.box (seed n a b (Landing.tail s))
    ((far (anchor (time n)) n).toNat+4+s.length)

theorem encoded (n : Nat) (a b : Bool) (s : List Bool) :
    Landing.machine.row (encode n a b s)=seed n a b (Landing.tail s) := by
  apply Landing.boxed (Landing.plate (lower n a b (Landing.tail s)))
  intro i hi
  have z : 0≤anchor (time n) := by unfold anchor;omega
  have g : anchor (time n)+7≤far (anchor (time n)) n := by unfold far;omega
  simp only [seed,patch,if_neg (by omega : ¬i≤anchor (time n)),
    if_neg (by omega : i≠anchor (time n)+6),if_neg (by omega : ¬i<far (anchor (time n)) n),
    if_neg (by omega : ¬i<far (anchor (time n)) n+3),if_neg (by omega : i≠far (anchor (time n)) n+3),
    Landing.tail,List.getElem?_eq_none (by omega : s.length≤(i-far (anchor (time n)) n-4).toNat)]
  rfl

theorem complete (n : Nat) (a b : Bool) (s : List Bool) :
    heard (Landing.machine.row (encode n a b s)) ↔ a=true ∧ b=false := by
  rw [encoded,alarm]

/-- Recurrence is on the same right-moving rays, not a repeat at the
fixed detector. Both successful and rejected writes recur. -/
theorem recurring (n : Nat) (a b : Bool) (s : List Bool) (k : Nat) :
    let x := Landing.machine.row (encode n a b s)
    let r := anchor (time n)
    let period := 2^(2*ticks n+1+s.length)
    Ready (frame x (period*k)) r n a b ∧
    frame x (period*k+ticks n) r=result a b := by
  rw [encoded]
  let x := seed n a b (Landing.tail s)
  let r := anchor (time n)
  let top := r+2*↑(ticks n)+↑s.length
  let width := 2*ticks n+1+s.length
  have z : r+7≤far r n := by unfold far;omega
  have high (i : Int) (hi : top<i) : x i=false := by
    have e : top=far r n+3+↑s.length := by rw [span]
    change patch _ r n a b _ i=false
    rw [patch,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),Landing.tail,List.getElem?_eq_none (by omega)]
    rfl
  have rep (u : Nat) (i : Int) (lo : r≤i) :
      frame x (2^width*k+u) i=frame x u i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := Cascade.prefix_period x top high width (2^width*k+u) (top-i)
        (by unfold top width;omega)
      rw [Nat.mul_succ,show 2^width*k+2^width+u=2^width*k+u+2^width by omega,←ih]
      unfold Cascade.frame at e
      rw [show top+↑(2^width*k+u+2^width)-(top-i)=i+↑(2^width*k+u+2^width) by omega,
        show top+↑(2^width*k+u)-(top-i)=i+↑(2^width*k+u) by omega] at e
      exact e
  have orig := ready n a b (Landing.tail s)
  have same (i : Int) (hi : r≤i) : frame x (2^width*k) i=x i := by
    simpa [Ruler.origin] using rep 0 i hi
  change Ready (frame x (2^width*k)) r n a b ∧ frame x (2^width*k+ticks n) r=result a b
  rw [rep _ r (Int.le_refl _)]
  refine ⟨⟨?_,?_,?_⟩,(write n a b (Landing.tail s)).2.1⟩
  · intro i hi
    rw [same _ (by omega)]
    exact orig.low i hi
  · intro i lo hi
    rw [same _ (by omega)]
    exact orig.gap i lo hi
  intro i hi
  rw [same _ (by omega)]
  exact orig.high i hi

end Rule30.ForwardLoom.Latch
