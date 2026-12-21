import Rule30.TrackSpoolSpindlePortalLogicRun

/-!
The gate's target is always clear at the eligible visits of the
unmodified register. Its two operands pass through all four possible
pairs every eight strobes. The gate therefore writes OR or NAND
directly, without an external XOR correction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

namespace Logic

def lower (m : Nat) := decide (m%2=1)
def upper (m : Nat) := decide (m%4=1 ∨ m%4=2)
def trio (m : Nat) := 4*(lower m).toNat + 2*(upper m).toNat
private def field := ((2^514-1)/3:Nat) <<< 17

private theorem strip : Packet.Has HeadPilot.flat (-17) 531 field := by
  have e : Plan.Packed.pack (fun i=>decide (17≤i ∧ i%2=1)) 531=field := by
    decide +kernel
  intro i h
  rw [←e,Plan.Packed.pack_bit,decide_eq_true h,Bool.true_and,HeadPilot.flat,
    Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

private theorem known (m : Nat) (a : m≤4) :
    q.stream (2*m) (-17)=false ∧ lo 1 (q.stream (2*m))=lower m ∧
    hi 1 (q.stream (2*m))=upper m := by
  have z : ∀i : Fin 5,Packet.agree 3 (Packet.evolve field (32*(2*i.val)+1))
    (trio i.val)=true := by decide +kernel
  have u := (strip.after (m:=3) (32*(2*m)+1) (by omega)).replace
    (m:=3) (b:=trio m) (by decide) (z ⟨m,by omega⟩)
  have t : (trio m).testBit 0=false ∧ (trio m).testBit 1=upper m ∧
      (trio m).testBit 2=lower m := by
    unfold trio;cases lower m <;> cases upper m <;> decide
  rw [lo,hi,adjacent.1,show 1+1=2 by decide,adjacent.2,HeadPilot.reference]
  have h (j : Nat) (i : Int) (l : j<3) (p : (-17:Int)+j=i) :
      Ruler.frame HeadPilot.flat (32*(2*m)+1) i=(trio m).testBit j := by
    rw [Ruler.frame,u j l];congr 1;omega
  exact ⟨(h 0 _ (by decide) (by decide)).trans t.1,
    (h 2 _ (by decide) (by decide)).trans t.2.2,
    (h 1 _ (by decide) (by decide)).trans t.2.1⟩

theorem below : q.tap 3< -17 := by
  have e := q.decreasing (show 2<3 by decide)
  rw [adjacent.2] at e
  by_cases h : q.tap 3= -17
  · have t := q.active 3 1
    rw [h,show 2^3*1=2*4 by decide,decide_eq_true (by decide)] at t
    exact False.elim (Bool.noConfusion (t.symm.trans (known 4 (by decide)).1))
  omega

theorem values (m : Nat) :
    q.stream (2*m) (-17)=false ∧ lo 1 (q.stream (2*m))=lower m ∧
    hi 1 (q.stream (2*m))=upper m := by
  have e := q.periodic (2*(m%4)) 3 (m/4)
  have z : 2*(m%4)+2^3*(m/4)=2*m := by omega
  rw [z] at e
  have h : lower (m%4)=lower m := by unfold lower;rw [show m%4%2=m%2 by omega]
  have u : upper (m%4)=upper m := by simp [upper]
  unfold lo hi
  rw [e _ below,e _ (q.decreasing (by omega)),e _ (q.decreasing (by omega)),←h,←u]
  exact known (m%4) (by omega)

end Logic

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
