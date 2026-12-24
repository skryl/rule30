import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollision

/-!
The same 195 guard bits accept every unbounded credit train. A full pulse
restores the plate. Only the incoming terminal marker selects one of its
two adjacent active-low outputs at the next fifteenth tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 2700
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

variable {x s : Tape} {n i j B k : Nat} {a : Bool} {f : Tape → Tape}

/-- Every queried pulse meets the same literal guard. -/
theorem preserved (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 195 (Race.Guard.bits false).testBit) (l : k≤i) :
    Window (steps x (15*k)) n 195 (Race.Guard.bits false).testBit := by
  have e := Renew.prefixTrain (r:=k) (AndWave.exactFront h) l
  have b : ∀z<195,drop x n z=(Race.Guard.bits false).testBit z := fun z u => w z u
  intro r hr
  change drop (steps x (15*k)) n r=_
  rw [Repeat.before,e,fillLocalMany b _ r hr]
  exact (Race.Guard.Stable.guard false).still _ _ hr

theorem decoded (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 195 (Race.Guard.bits false).testBit)
    (l : k≤i) (p : 0<k) :
    steps x (15*k+15) (n+12)=false ∧
    steps x (15*k+15) (n+13)=(!(a && (k==i))) ∧
    steps x (15*k+15) (n+14)=(!(!a && (k==i))) := by
  have h₁ : Primed x n pulse (15*((i-k)+k)) (Turn.lead a) :=
    by rw [Nat.sub_add_cancel l];exact h
  have t := pair (Race.consume p h₁) (preserved h w l)
  have e : (i-k==0)=(k==i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq];omega
  rw [e] at t
  rw [steps_add]
  exact t

theorem contact (p : Reread.Ready x n (B+i) j a (Reread.wire false s))
    (l : k≤credit i j) :
    steps x (808+15*B+15*k+15) (n+1132)=false ∧
    steps x (808+15*B+15*k+15) (n+1133)=(!((j != 0) && (k==credit i j))) ∧
    steps x (808+15*B+15*k+15) (n+1134)=(!(!(j != 0) && (k==credit i j))) := by
  obtain ⟨h,b⟩ := p.toInput.transfer
  have e := (Stage.unpack b).1
  have t := decoded h.forward e (k:=52+B+k) (by omega) (by omega)
  rw [show (52+B+k==52+B+credit i j)=(k==credit i j) by
    apply Bool.eq_iff_iff.mpr;simp only [beq_iff_eq];omega] at t
  rw [show 808+15*B+15*k+15=28+(15*(52+B+k)+15) by omega,steps_add]
  rw [show n+1120+12=n+1132 by omega,show n+1120+13=n+1133 by omega,show n+1120+14=n+1134 by omega] at t
  exact t

theorem synchronized (p : Supports f n B i j) (u : Flow.Program) (l : k≤credit i j) :
    let y := Flow.ready f n B j u
    steps y (780+15*k+15) (n+1132)=false ∧
    steps y (780+15*k+15) (n+1133)=(!((j != 0) && (k==credit i j))) ∧
    steps y (780+15*k+15) (n+1134)=(!(!(j != 0) && (k==credit i j))) := by
  let s := Chain.seed (u 0+1)
  have a := (p s).size
  have z : 1135≤Flow.size (u 0) := by unfold Flow.size span;omega
  have q : Reread.Ready (f s) n (B+i) j false
      (Reread.wire false (Rec.concat Choice.bits.testBit 635 (Choice.copies (3+(u 0+1)) Chain.bridge))) := p s
  have r := contact q l
  have e := Flow.headAt p (u 0) (Flow.film (Flow.next u) (Divide.reload (u 0) j))
  dsimp only [Flow.ready]
  rw [Flow.splitFilm u j,through e _ _ (by omega),through e _ _ (by omega),through e _ _ (by omega),
    Flow.head,←steps_add,show 28+15*B+(780+15*k+15)=808+15*B+15*k+15 by omega]
  exact r

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
