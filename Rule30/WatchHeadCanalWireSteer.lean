import Rule30.WatchHeadCanalWireResult
import Rule30.WatchHeadCanalWireTruth

/-! A physical distinction between a raw bit and a whole program.
The seven-tick image of a program toggle is still local but depends
on the first tape bit. It can be computed without a moving parser.
All switches below are diagnostic operations on copies. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat) (p a b : Bool)

/-- An AND, an XOR, two input copies and a stored program bit appear
inside a single bounded region on the raw read row. -/
theorem field :
    let x := run (place n p a b) 7
    x (root n+↑(23:Nat))=b ∧ x (root n+↑(36:Nat))=a ∧
    x (root n+↑(39:Nat))=(p && a) ∧ x (root n+↑(40:Nat))=(p ^^ a) ∧
    x (root n+↑(44:Nat))=p := by
  intro x
  have cell (i j : Nat) (e : i+7=j) :
      x (root n+↑j)=(Ray.walk (bits p a b) 7).testBit i := by
    rw [show root n+↑j=root n+↑i+↑(7:Nat) by omega]
    exact (upper n p a b).run 7 i
  rw [cell 16 23 rfl,cell 29 36 rfl,cell 32 39 rfl,cell 33 40 rfl,cell 37 44 rfl]
  cases p <;> cases a <;> cases b <;> decide +kernel

/-- For these eight inputs the complete verdict is available early.
The time-seven probe requires a clock. The stationary pair does not. -/
theorem early :
    let x := place n p a b
    (run x 7 (root n+↑(39:Nat))=true ↔ marked p a b) ∧
    (Watched.alarm.eventually x ↔ run x 7 (root n+↑(39:Nat))=true) := by
  have e : run (place n p a b) 7 (root n+↑(39:Nat))=true ↔ marked p a b := by
    rw [(field n p a b).2.2.1,Bool.and_eq_true,answer]
  have h := (works n p a b).2.2.1
  rw [installed] at h
  exact ⟨e,h.trans e.symm⟩

def stencil (a : Bool) : Nat := if a then 0x3700000000 else 0x36c0000000

def stampWith (m : Nat) (x : Row) : Row := fun i =>
  x i ^^ m.testBit (i-(root n+7)).toNat


/-- Inspect only one surviving copy of the first letter to choose the mask. -/
def exchange (x : Row) : Row :=
  stampWith n (stencil (x (root n+36))) x

theorem exactChange :
    exchange n (run (place n p a b) 7)=run (place n (!p) a b) 7 := by
  have e : run (place n p a b) 7 (root n+36)=a := (field n p a b).2.1
  rw [exchange,e]
  funext i
  unfold stampWith
  by_cases h : i<root n+7
  · rw [show (i-(root n+7)).toNat=0 by omega,
        show (stencil a).testBit 0=false by cases a <;> decide, Bool.xor_false]
    apply light_cone
    intro j _ l
    rw [←(pins n p a b).1,flip,trial,if_neg (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=root n+↑j+↑(7:Nat) := ⟨(i-root n-7).toNat,by omega⟩
  rw [show (root n+↑j+↑(7:Nat)-(root n+7)).toNat=j by omega]
  have u := (upper n p a b).run 7 j
  have v := (upper n (!p) a b).run 7 j
  rw [Ruler.frame] at u v
  rw [u,v,←Nat.testBit_xor]
  apply congrArg (fun z : Nat => z.testBit j)
  cases p <;> cases a <;> cases b <;> decide +kernel


/-- All future sites agree with the ordinary orbit of the other program. -/
theorem allFuture (t : Nat) :
    run (exchange n (run (place n p a b) 7)) t = run (place n (!p) a b) (7+t) := by
  rw [exactChange,run_add]

/-- No fixed set of flips, even with infinite support, can exchange
the two programs for both possible leading data letters at tick seven. -/
theorem requiresData :
    ¬∃ m : Row, ∀ a : Bool, ∀ i : Int,
      (run (place n p a b) 7 i ^^ m i) = run (place n (!p) a b) 7 i := by
  rintro ⟨m, h⟩
  have h₀ := h false (root n+↑(39:Nat))
  have h₁ := h true (root n+↑(39:Nat))
  rw [(field n p false b).2.2.1, (field n (!p) false b).2.2.1] at h₀
  rw [(field n p true b).2.2.1, (field n (!p) true b).2.2.1] at h₁
  cases p <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
