import Rule30.CyclicScanTwinEdit
import Rule30.CyclicScanTwinDirect

/-! A common periodic control tail with two independent live channels.
The second output stores the first input. The first output is the XOR.
Each bit visits both lanes infinitely often, also after a diagnostic edit. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
set_option Elab.async false

def spin (z : Bits) : Bits := (z.1 ^^ z.2,z.1)
def orbit : Code := fun _ => spin

theorem periodicSpin : Periodic orbit 0 1 := ⟨by decide,fun _ _ => rfl⟩

theorem cycle (z : Bits) : spin (spin (spin z))=z := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem returns (z : Bits) (n k : Nat) : eval orbit n z (3*k)=z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3*k+1+1+1 by omega,eval,eval,eval,ih]
    exact cycle z

theorem reread (z u : Bits) (e : Row) (n k : Nat) :
    let r := modify (seed orbit z e) n u
    let j := site (n+3*k)
    run r (471*k) (j+10)=u.1 ∧ run r (471*k) (j+6)=u.2 ∧
      run r (471*k+157) (j-65)=(u.1 ^^ u.2) ∧ run r (471*k+157) (j-69)=u.1 ∧
      run r (471*k+314) (j-140)=u.2 ∧ run r (471*k+314) (j-144)=(u.1 ^^ u.2) := by
  obtain ⟨a,b,_⟩ := resume orbit z u e n (3*k)
  obtain ⟨c,d,_⟩ := resume orbit z u e n (3*k+1)
  obtain ⟨p,q,_⟩ := resume orbit z u e n (3*k+1+1)
  rw [show 157*(3*k)=471*k by omega,returns] at a b
  rw [show 157*(3*k+1)=471*k+157 by omega,eval,returns] at c d
  rw [show 157*(3*k+1+1)=471*k+314 by omega,eval,eval,returns] at p q
  have s : (spin (spin u)).1=u.2 := by
    rcases u with ⟨i,j⟩
    cases i <;> cases j <;> rfl
  rw [show site (n+(3*k+1))+10=site (n+3*k)-65 by unfold site;omega] at c
  rw [show site (n+(3*k+1))+6=site (n+3*k)-69 by unfold site;omega] at d
  rw [show site (n+(3*k+1+1))+10=site (n+3*k)-140 by unfold site;omega] at p
  rw [show site (n+(3*k+1+1))+6=site (n+3*k)-144 by unfold site;omega] at q
  exact ⟨a,b,c,d,p.trans s,q⟩

set_option exponentiation.threshold 512 in
theorem common :
    ∃u r : Nat,0<r ∧ u+r≤232+2^314 ∧
      ∀z : Bits,∀e : Row,∀j : Int,j≤ -1-↑u → seed orbit z e (j-r)=seed orbit z e j :=
  periodicSpin.west

end Rule30.CyclicScan.Twin
