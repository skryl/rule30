import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnResult
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowFrame

/-!
Use two forward marker indices as clock intervals. The ray shift
lands on a full-period boundary. A fixed linear pulse delay places
the next weighted dividend on the same track with the rear reset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

def Fresh (x : Row) (u : Flow.Program) (i : Nat) :=
  ∃f n B, Supports f n B i 0 ∧ x=Flow.row f n B 0 u

def turns (D k a : Nat) := (2*D)*(k+a+6)
def pause (G D k a s : Nat) :=
  G*(k+(2*D)*(k+5)+(2*D-s))+(G*D-1)*a+k/D
def wake (G D k a s : Nat) := 30840*(G*turns D k a)+15*pause G D k a s
def westward (G D k a : Nat) := 45279*(G*turns D k a)
def port (x : Row) (G D k a s : Nat) :=
  Flow.view x (wake G D k a s) (westward G D k a)

variable {G M D s : Nat} {g : Bank} {x : Row}

theorem again (v : 0<G) (M : Nat) (g : Bank) (a : Nat) :
    Flow.after (punch G M g) (start G (M*a))=punch G M g := by
  funext k
  dsimp only [Flow.after,punch,start]
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left]

theorem balance (l : s<D) (v : 0<G) (k a : Nat) :
    pause G D k a s+dividend G D (D*a+s)=dividend G D k+G*turns D k a := by
  have u : 0<G*D := Nat.mul_pos v (by omega)
  have d : (D*a+s)/D=a := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]
  have e : (G*D-1)*a+a=G*(D*a) := by
    rw [←Nat.succ_mul,show (G*D-1).succ=G*D by omega,Nat.mul_assoc]
  have z : G*(2*D-s)+G*s=G*(2*D) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have r : G*(2*D*a)=2*(G*(D*a)) := by
    rw [Nat.mul_assoc 2 D a,←Nat.mul_assoc G 2,Nat.mul_comm G 2,Nat.mul_assoc 2 G]
  have b : G*turns D k a=G*(2*D*(k+5))+G*(2*D)+2*(G*(D*a)) := by
    rw [turns,show k+a+6=k+5+1+a by omega,Nat.mul_add,Nat.mul_succ,Nat.mul_add,Nat.mul_add,r]
  rw [pause,dividend,dividend,d,b,Nat.mul_add G (k+_),Nat.mul_add G k,Nat.mul_add G (D*a)]
  omega

theorem reopen (h : ∀s<2*D,g s<G) (l : s<D) {k : Nat}
    (p : Fresh x (punch G (2*D) g) (dividend G D k)) (a : Nat) :
    Fresh (port x G D k a s) (punch G (2*D) g) (dividend G D (D*a+s)) := by
  obtain ⟨f,n,B,w,rfl⟩ := p
  let u := punch G (2*D) g
  let r := start G (turns D k a)
  have t : 0<2*D := by omega
  have v : 0<G := Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0 t)
  obtain ⟨b,C,z,m⟩ := Flow.walk w u r
  have zero : Flow.state u 0 r=0 := (every h t _).1
  have earn : Flow.earned u 0 r=G*turns D k a := (every h t _).2.1
  have rest : Flow.after u r=u := again v _ _ _
  have A : Flow.elapsed u r=30840*(G*turns D k a) := (boundary h t _).1
  have L : Flow.distance u r=westward G D k a := (boundary h t _).2
  rw [zero,earn] at z
  rw [zero,rest] at m
  have q := balance l v k a
  refine ⟨_,_,_,Flow.spending z q,?_⟩
  change Flow.view (Double.config (Flow.ready f n B 0 u) n) (wake G D k a s)
    (westward G D k a)=Double.config (Flow.ready b (n+Flow.distance u r)
      (C+pause G D k a s) 0 u) (n+Flow.distance u r)
  rw [Flow.later,wake,←A,←L,steps_add,m,Flow.delay z q]

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
