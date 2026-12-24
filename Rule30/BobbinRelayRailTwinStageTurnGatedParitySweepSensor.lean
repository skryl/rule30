import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepTable

/-!
An explicit bounded observer state. Each step checks just a five-site window.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Check a five-bit input in ray order. Only entries 0 through 4 are used. -/
def inspect (p : Bool) (a : Fin 11) (f : Tape) : Option Nat :=
  let y := (key p a.val).testBit
  let j := seek f y 4
  if f j=y j then none else some j

def bounded (w : Nat) : Fin 11 := ⟨min w 10,by omega⟩
def advance (a : Fin 11) := bounded (a.val+1)

def window (x : Row) (t : Nat) (z : Int) : Tape :=
  fun j => Rule30.run x t (z-↑(j%5))

theorem finite (w : Nat) : bounded (w+1)=advance (bounded w) := by
  apply Fin.ext
  unfold advance bounded
  simp only
  omega

theorem stays (p : Bool) (a : Fin 11) (f : Tape)
    (h : ∀i<5,f i=(key p a.val).testBit i) : inspect p a f=none := by
  let y := (key p a.val).testBit
  have v := (scanning f y 4).1
  have e := h (seek f y 4) (by omega)
  exact if_pos e

theorem selects (p : Bool) (a : Fin 11) (f : Tape) {i : Nat}
    (l : i<5) (h : ∀j<i,f j=(key p a.val).testBit j)
    (d : f i≠(key p a.val).testBit i) : inspect p a f=some i := by
  let y := (key p a.val).testBit
  obtain ⟨_,g,z⟩ := scanning f y 4
  have w : f (seek f y 4)≠y (seek f y 4) := by
    intro e
    have u := z e
    rw [u] at e g
    apply d
    by_cases k : i=4
    · rw [k];exact e
    exact g i (by omega)
  have t : seek f y 4=i := Split.only (x:=f) (y:=y) ⟨g,w⟩ ⟨h,d⟩
  exact (if_neg w).trans (congrArg some t)

theorem range (p : Bool) (a : Fin 11) (f : Tape) (i : Nat)
    (h : inspect p a f=some i) : i<5 := by
  unfold inspect at h
  dsimp only at h
  split at h
  · contradiction
  cases h
  exact Nat.lt_succ_of_le (scanning _ _ 4).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
