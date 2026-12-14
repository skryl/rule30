import Rule30.ForwardSwitchCycle
import Rule30.ForwardSwitchEchoTable

/-!
Each visit writes B once. Its final value is still present at the
next load. One physically calibrated sample on the next visit uses
this B to choose an address. Reversing B alone reverses every later
choice of that transfer.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through flipSite earlier)

def Block.echo (b : Block) := ForwardSwitch.echo b.slot.code (b.slot.mode b.base).flip
def Block.source (b : Block) := b.slot.flight+b.echo.source
def Block.target (b : Block) := b.slot.flight+b.echo.target
def Block.sign (b : Block) := b.echo.sign ^^ b.echo.swap
def Block.control (b : Block) (x : Tape) (k : Nat) :=
  (b.view (b.visits x k) b.source).raw.b ^^ b.echo.swap
def Block.written (b : Block) (x : Tape) (k : Nat) :=
  (b.view (b.visits x k) b.second).raw.b

variable {b : Block} {x z : Tape}

theorem Active.ordered (h : Active b) : b.source<b.target ∧ b.target<b.period := by
  have p := valid_echo b.slot.code (b.slot.mode b.base).flip
  have a : b.echo.source<b.echo.target ∧ b.echo.target≤2128 := ⟨p.1,p.2.1⟩
  have := h.span
  unfold Block.source Block.target Block.period
  omega

theorem Active.signal (h : Active b) (a : Through x b.base b.d) :
    let r := b.view x b.source
    r.raw.b=((b.loaded x).b ^^ b.echo.sign) ∧
    (b.view x b.target).targets=r.targets.toggle (r.raw.b ^^ b.echo.swap) := by
  have p := valid_echo b.slot.code (b.slot.mode b.base).flip
  have v : b.echo.source<b.echo.target ∧ b.echo.target≤2128 := ⟨p.1,p.2.1⟩
  have g := h.circuit.arm.copy a
  have := b.bounds
  let z := steps x b.slot.flight
  have c := p.2.2 (z (b.d+1)) (cells z (b.d+1)).index
  dsimp only [Block.loaded,Block.view,Block.source,Block.target,Block.start,Block.d]
  rw [observed g _ (by omega),observed g _ (by omega),observed g _ (by omega)]
  exact c

theorem Active.use (h : Active b) (e : Through x (steps b.base b.source) b.d) :
    let v := frame x b.d
    (b.view x (b.target-b.source)).targets=v.targets.toggle (v.raw.b ^^ b.echo.swap) := by
  have k := h.signal (lift (s:=b.slot) (x:=b.base) (z:=b.base) (fun _ _ => rfl) e)
  dsimp only at k
  rw [b.now,b.undo _ (Nat.le_of_lt h.ordered.1)] at k
  exact k.2

theorem Active.saved (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.written x k=(!(b.state x k).b) ∧ (b.state x (k+1)).b=b.written x k := by
  have p : b.written x k=(!(b.state x k).b) :=
    congrArg Pair.left (Both.complement (h.run a k))
  rw [p,h.next a]
  exact ⟨rfl,rfl⟩

theorem Active.control (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.control x k=((b.state x k).b ^^ b.sign) := by
  have p := (h.signal (h.circuit.retain a k)).1
  unfold Block.control Block.state Block.visits Block.sign
  rw [p,Bool.xor_assoc]

theorem Active.switched (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.control x (k+1)=(!b.control x k) := by
  rw [h.control a,h.control a,h.next a,(b.toggled _).2,Bool.not_xor]

theorem Active.use_next (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    let v := b.visits x (k+1)
    (b.view v b.target).targets=(b.view v b.source).targets.toggle
      (b.written x k ^^ b.sign) := by
  have t := h.control a (k+1)
  rw [(h.saved a k).2] at t
  rw [←t]
  exact (h.signal (h.circuit.retain a (k+1))).2

def Block.delay (b : Block) (k : Nat) :=
  b.period*(k+1)+b.source-b.second

theorem Active.later (h : Active b) (e : Through x (steps b.base b.second) b.d)
    (k : Nat) : Through (steps x (b.delay k)) (steps b.base b.source) b.d := by
  have t := h.circuit.retain (lift (s:=b.slot) (x:=b.base) (z:=b.base)
    (fun _ _ => rfl) e) (k+1)
  have p := t.time b.source
  have := h.order
  have m : b.second≤b.period*(k+1)+b.source := by rw [Nat.mul_succ];omega
  unfold Place.visit at p
  rw [←steps_add,show b.slot.period*(k+1)+b.source=b.second+b.delay k by
    change b.period*(k+1)+b.source=_
    unfold Block.delay
    omega,steps_add,cancel] at p
  exact p

theorem Active.resumeB (h : Active b) (e : Through x (steps b.base b.second) b.d)
    (k : Nat) :
    let v := steps x (b.delay k)
    let z := steps (flipSite x (b.d+2)) (b.delay k)
    let r := (frame v b.d).raw.b ^^ b.echo.swap
    (b.view v (b.target-b.source)).targets=(frame v b.d).targets.toggle r ∧
    (b.view z (b.target-b.source)).targets=(frame z b.d).targets.toggle (!r) := by
  have p : Through (flipSite x (b.d+2)) x (b.d+1) :=
    earlier _ (show b.d+1<b.d+2 by omega)
  have q : ForwardCarry.Difference (flipSite x (b.d+2)) x ⟨b.d+1⟩ :=
    ⟨p,by simp [ForwardCarry.Gate.site,flipSite]⟩
  have a : Through (flipSite x (b.d+2)) (steps b.base b.second) b.d :=
    fun i t => (p i (by omega)).trans (e _ t)
  have c : (frame (steps (flipSite x (b.d+2)) (b.delay k)) b.d).raw.b=
      (!(frame (steps x (b.delay k)) b.d).raw.b) := (q.time _).bit
  dsimp only
  rw [h.use (h.later a k),c,Bool.not_xor]
  exact ⟨h.use (h.later e k),rfl⟩

end Rule30.ForwardSwitch
