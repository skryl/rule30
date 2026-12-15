import Rule30.MotorEchoFamily

/-! One unedited input cell is conveyed through arbitrarily large
growing counters. At the generated address, the two orbits first
differ. The physical XOR on the command ray determines the return.
Only the explicitly labeled diagnostic changes an intermediate cell. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Grow
open Rotor.Front.Pair
open Signal (heard matchAt)
open Loop (flipAt)

variable (q : Nat) (b : Bool)

theorem complete : heard (machine.row (patch q b)) ↔ b=false := by
  rw [initial,alarm]

theorem address_signal :
    heard (launch q b) ↔ run (launch q b) (writeTime q) (read q)=false :=
  reads_marker commands _ _ q (ready q b)

/-- A single change at the deeper marker reverses the rejection.
Nothing to its right has been replaced by an accepting wake. -/
theorem edited :
    ¬heard (launch q true) ∧
    heard (flipAt true (read q) (run (launch q true) (writeTime q))) := by
  have e : target q<Compass.count commands (value true) (rounds q) := by
    rw [growth]
    change target q<2+rounds q
    unfold target rounds
    omega
  exact diagnostic commands _ _ q e

theorem logic :
    let x := launch q b
    let j := port (rounds q) (wait q)+↑(wait q)
    let u := writeTime q+wait q
    run x u j=true ∧ run x u (j+1)=false ∧ run x u (j+2)=b ∧
    run x (u+1) (j+1)=(!b) ∧ run x (u+1+11) (j+1-9)=(!b) := by
  have h := command_echo commands _ _ q (ready q b)
  have d := direction commands _ _ q (ready q b)
  have hi : decide (target q<Compass.count commands (value b) (rounds q))=b := by
    rw [growth]
    cases b <;> simp [target,value,rounds] <;> omega
  have eq : result commands (value b) (rounds q) q=(!b) := by
    rw [result,growth]
    cases b <;> simp [target,value,rounds] <;> omega
  dsimp only
  refine ⟨h.2.1,h.2.2.1,h.2.2.2.1.trans hi,h.2.2.2.2.trans eq,?_⟩
  rw [Nat.add_assoc (writeTime q) (wait q) 1,
    show port (rounds q) (wait q)+↑(wait q)+1-9=
      head (port (rounds q) (wait q)) (wait q)+27 by unfold head;omega]
  exact d.2.trans eq

/-- Given any distance m, both rows initially vanish from m cells
before the eventual read address onward. They agree strictly below
that address at the read tick. One site-zero observer separates them. -/
theorem unbounded (m : Nat) :
    ∃ k, m<writeTime k ∧
      (∀ v : Bool, ∀ i≥read k-↑m, launch k v i=false) ∧
      (∀ i<read k, run (launch k false) (writeTime k) i=run (launch k true) (writeTime k) i) ∧
      run (launch k false) (writeTime k) (read k)=false ∧
      run (launch k true) (writeTime k) (read k)=true ∧
      (∀ u≤m, ¬matchAt (launch k false) u) ∧ heard (launch k false) ∧ ¬heard (launch k true) := by
  let k := m+1
  have le : m<writeTime k := by unfold k writeTime rounds;omega
  have h := first_difference k
  refine ⟨k,le,?_,h.1,h.2.1,h.2.2,?_,(alarm _ _).mpr rfl,(edited k).1⟩
  · intro v i hi
    apply blank
    rw [slot] at hi
    unfold rounds at hi
    unfold k at *
    omega
  intro u hu
  exact early _ _ _ (by unfold delivery;omega)

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Grow
