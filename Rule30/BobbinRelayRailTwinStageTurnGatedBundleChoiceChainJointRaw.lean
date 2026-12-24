import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJoint

/-!
Two successive values at the same site. Before arrival both are
low. At arrival one tick identifies an occupied rear, the next one
identifies a clear rear. These are raw forward Rule 30 samples.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

namespace Chain

namespace Joint

variable {x s : Tape} {f : Tape → Tape} {n B i j k : Nat}

theorem contact (p : Reread.Ready x n (B+i) j false (Reread.wire false s))
    (l : k≤i) :
    steps x (28+15*B+(293+15*k)) (n+408)=((j==0) && (k==i)) ∧
    steps x (28+15*B+(292+15*k)) (n+407)=((j != 0) && (k==i)) := by
  obtain ⟨h,d⟩ := p.toInput.toLoaded.crossing
  have w : Window (steps x 28) (n+407) 2 Race.plus :=
    fun r u => (Stage.unpack d).1 r (by omega)
  have e := decoded h.forward w (k:=19+B+k) (by omega) (by omega)
  rw [show (19+B+k==B+i+19)=(k==i) by
    apply Bool.eq_iff_iff.mpr;simp only [beq_iff_eq];omega,
    show (!(j != 0))=(j==0) by change (!(!(j==0)))=(j==0);rw [Bool.not_not],show n+407+1=n+408 by omega] at e
  rw [show 28+15*B+(293+15*k)=28+(15*(19+B+k)+8) by omega,
    show 28+15*B+(292+15*k)=28+(15*(19+B+k)+7) by omega,
    steps_add x 28 (15*(19+B+k)+8),steps_add x 28 (15*(19+B+k)+7)]
  exact e

theorem localRead (p : Supports f n B i j) (u : Flow.Program) (l : k≤i) :
    let y := Flow.ready f n B j u
    steps y (293+15*k) (n+408)=((j==0) && (k==i)) ∧
    steps y (292+15*k) (n+407)=((j != 0) && (k==i)) := by
  let s := Chain.seed (u 0+1)
  have z : 409≤Flow.size (u 0) := by unfold Flow.size span;omega
  have q : Reread.Ready (f s) n (B+i) j false
      (Reread.wire false (Rec.concat Choice.bits.testBit 635 (Choice.copies (3+(u 0+1)) Chain.bridge))) := p s
  have e := Flow.headAt p (u 0) (Flow.film (Flow.next u) (Divide.reload (u 0) j))
  dsimp only [Flow.ready]
  rw [Flow.splitFilm u j,through e _ _ (by omega),through e _ _ (by omega),
    Flow.head,←steps_add,←steps_add]
  exact contact q l

def tick (u : Flow.Program) (r k : Nat) := Flow.elapsed u r+293+15*k
def site (u : Flow.Program) (r k : Nat) : Int := ↑(tick u r k)-↑(Flow.distance u r)-1
def flash (x : Row) (u : Flow.Program) (r k : Nat) :=
  Rule30.run x (tick u r k) (site u r k)
def busy (x : Row) (u : Flow.Program) (r k : Nat) :=
  Rule30.run x (tick u r k-1) (site u r k)

theorem physical (p : Supports f n B i j) (u : Flow.Program) (r : Nat)
    (l : k≤i+Flow.earned u j r) :
    let y := Flow.row f n B j u
    let z := k==i+Flow.earned u j r
    let a := Flow.state u j r
    flash y u r k=((a==0) && z) ∧ busy y u r k=((a != 0) && z) := by
  obtain ⟨g,C,v,h⟩ := Flow.walk p u r
  obtain ⟨e,w⟩ := localRead v (Flow.after u r) l
  rw [←h,←steps_add,←run_eq] at e w
  dsimp only [atTime,Cascade.frame] at e w
  dsimp only [flash,busy,tick,site,Flow.row]
  rw [Double.translate,Double.translate]
  constructor
  · rw [←e];congr 1 <;> omega
  rw [←w];congr 1 <;> omega

end Joint

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
