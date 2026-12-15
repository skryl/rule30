import Rule30.MotorEchoGate
import Rule30.MotorLoopCausal

/-! A marker at a generated address is the actual datum. A separate
diagnostic inserts one earlier marker by flipping a single cell. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Rotor.Front (shift)
open Rotor.Front.Pair
open Signal (heard)
open Loop (flipAt)

def pin (m : Nat) : Int := 202*↑m-2
def address (n q : Nat) := port n (wait q)+1+pin (target q)

private theorem stock (m : Nat) (i : Nat) (hi : i<5) :
    Compass.stock 0 (202*(m:Int)-5+↑i)=(25:Nat).testBit i := by
  rw [Compass.stock,Compass.bit.same (j:=90+↑i) (by omega)]
  exact (show ∀ j : Fin 5, Compass.bit (90+↑j.val)=(25:Nat).testBit j.val
    by decide +kernel) ⟨i,hi⟩

variable {x : Row} {m v : Nat}

theorem below_pin (h : Compass.Record m x) (pos : 0<m) (i : Int)
    (lo : 0≤i) (hi : i<pin m) : x i=Compass.stock 0 i := by
  by_cases e : i<202*(m:Int)-5
  · exact h.1 i lo (by rw [Compass.gap,if_neg (by omega)];exact e)
  let j := (i-(202*↑m-5)).toNat
  have small : j<3 := by unfold j;unfold pin at hi;omega
  have a := h.2
  rw [Compass.form,Compass.gap,if_neg (by omega),if_neg (by omega)] at a
  have bit := a.1 j (by change j<5;omega)
  rw [show i=202*(m:Int)-5+↑j by unfold j;omega,bit,stock _ _ (by omega)]
  exact (show ∀ j : Fin 3, Compass.Form.right.word.testBit j.val=(25:Nat).testBit j.val
    by decide) ⟨j,small⟩

theorem pin_value (h : Compass.Record v x) (pos : 0<m) (le : m≤v) :
    x (pin m)=decide (m<v) := by
  by_cases e : m=v
  · subst v
    rw [decide_eq_false (by omega)]
    exact (h.positive (by omega)).1
  rw [below_pin h (by omega) _ (by unfold pin;omega) (by unfold pin;omega),
    decide_eq_true (by omega),pin,Compass.stock,Compass.bit.same (j:=93) (by omega)]
  decide

theorem insert (h : Compass.Record v x) (pos : 0<m) (lt : m<v) :
    Compass.Record m (flipAt true (pin m) x) := by
  rw [Compass.Record,Compass.form,Compass.gap,if_neg (by omega),if_neg (by omega)]
  refine ⟨?_,?_,0,by decide,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  · intro i lo hi
    rw [flipAt,decide_eq_false (show i≠pin m by unfold pin;omega),Bool.and_false,
      Bool.xor_false,below_pin h (by omega) _ lo (by unfold pin;omega)]
  intro i hi
  change i<5 at hi
  rw [flipAt,below_pin h (by omega) _ (by omega) (by unfold pin;omega),
    stock _ _ hi,Bool.true_and,decide_eq_decide.mpr
      (show 202*(m:Int)-5+↑i=pin m ↔ i=3 by unfold pin;omega)]
  exact (show ∀ i : Fin 5,
    ((25:Nat).testBit i.val ^^ decide (i.val=3))=Compass.Form.right.word.testBit i.val
    by decide) ⟨i,hi⟩

variable (p : Program) (n c q : Nat)

theorem at_read :
    Compass.Record (Compass.count p c n) (shift (lastRow p n 1 (wait q) c) (port n (wait q)+1)) := by
  have h := physical p n 1 (wait q) c (by decide) (Nat.le_refl _)
  rw [show stage n 1 (wait q) n=port n (wait q)+1 by
    unfold stage start port Compass.base;omega] at h
  exact h

theorem observed (lo : target q≤Compass.count p c n) :
    lastRow p n 1 (wait q) c (address n q)=decide (target q<Compass.count p c n) := by
  have h := pin_value (at_read p n c q) (by unfold target;omega) lo
  rwa [shift,Int.add_comm] at h

theorem reads_marker (lo : target q≤Compass.count p c n) :
    heard (seed p n 1 (wait q) c) ↔ lastRow p n 1 (wait q) c (address n q)=false := by
  rw [answer p n c q lo,observed p n c q lo,decide_eq_false_iff_not]
  omega

/-- Diagnostic only. A count strictly above the threshold always
rejects. Changing just the cell at the threshold makes it accept. -/
theorem diagnostic (lt : target q<Compass.count p c n) :
    let y := lastRow p n 1 (wait q) c
    ¬heard (seed p n 1 (wait q) c) ∧ heard (flipAt true (address n q) y) := by
  let y := lastRow p n 1 (wait q) c
  let z := flipAt true (address n q) y
  have e : shift z (port n (wait q)+1)=
      flipAt true (pin (target q)) (shift y (port n (wait q)+1)) := by
    funext i
    unfold z
    simp only [shift,flipAt,Bool.true_and,address]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  have high : Compass.Record (target q) (shift z (port n (wait q)+1)) := by
    rw [e]
    exact insert (at_read p n c q) (by unfold target;omega) lt
  have l : Low z (clock n 1 (wait q)) (port n (wait q)) (wait q) := by
    intro i hi
    unfold z y
    rw [flipAt,decide_eq_false (show i≠address n q by unfold address pin target;omega),
      Bool.and_false,Bool.xor_false]
    exact restored p n 1 (wait q) c (by decide) i hi
  refine ⟨?_,(detection l (read_drive n q high (Nat.le_refl _)) (room n _)).mpr
    (decide_eq_true rfl)⟩
  rw [answer p n c q (Nat.le_of_lt lt)]
  omega

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
