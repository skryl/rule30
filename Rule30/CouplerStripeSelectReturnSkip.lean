import Rule30.CouplerStripeSelectReturnDock

/-! A delayed address is fed to the next block despite two intervening constant commands. The preparation is independent of that address. -/
namespace Rule30.WriteChain.Select.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance Shared)

def first (p : Bool) := mode p p (!p)

def place (i : Int) (n m : Nat) := port (port (i-1) m) n

def load (y : Row) (i : Int) (n m : Nat) (p : Bool) :=
  Code.build (Code.build (before y (i-1)) (i-1) second m) (port (i-1) m) (first p) n

def wait (n m : Nat) := delay n+delay m+4

def value (p b : Bool) := !(p ^^ b)

theorem forced (p b : Bool) : emit (first p) b=true := by
  cases p <;> cases b <;> rfl

theorem send (x y : Row) (i : Int) (n m : Nat) (p b : Bool)
    (l : 1≤i) (w : y (i-1)=false) (h : Dock x (load y i n m p) (place i n m) b) :
    let u := delay n
    let v := u+delay m
    let j := port (i-1) m
    Command (right x u) j true ∧
    Window (right x u) j (p ^^ b) (other (first p) b) ∧
    Match (right x v) (i-1) (output second true) 7 ∧
    Trail.Tail (right x v) (i-1) true (p ^^ b) ∧
    Dock (right x (wait n m)) y i (value p b) := by
  dsimp only
  unfold load place at h
  have a : 0≤port (i-1) m := by unfold port;omega
  have s := h.next a
  rw [forced] at s
  have g := (h.ready a).contact.2
  obtain ⟨d,e,f⟩ := resume s (by omega) w _ g
  rw [show i-1+1=i by omega] at d
  rw [wait,Switch.Register.add _ (delay n) (delay m),
    Nat.add_assoc,Switch.Register.add]
  exact ⟨s.command,g,e,f,d⟩

theorem shielded (y : Row) (i : Int) (r : Record) (n : Nat) :
    Code.build y i r n (port i n-1)=false := by
  have a := large n
  rw [show port i n-1=i+↑(2*delay n-1:Nat) by unfold port;omega,Code.cells]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width r)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.WriteChain.Select.Return
