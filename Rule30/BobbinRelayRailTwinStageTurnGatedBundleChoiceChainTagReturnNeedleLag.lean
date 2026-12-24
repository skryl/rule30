import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleStep

/-!
The rear command width is measured by a third forward track. The
first high arrives within one half-slot. Every preceding sample is
low. The only control used here is the existing marker contact.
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

namespace Needle
open Flow.Paths

variable {G M D k a j : Nat} {g : Bank} {x : Row}

def gap (z : Nat) : Point := (780+14850*z,1120+21796*z)
def lag (G D k a z : Nat) := Flow.Paths.join (spot G D k a) (gap z)

theorem lagStride (G D k a z : Nat) :
    lag G D k a (z+1)=Flow.Paths.join (lag G D k a z) (14850,21796) := by
  dsimp only [lag,gap,Flow.Paths.join]
  apply Prod.ext <;> dsimp <;> omega

theorem gapOK (z : Nat) : localStep (gap z) := by
  dsimp only [gap,localStep];omega

theorem vacant (h : ∀s<M,g s<G) (p : 0<M) (r z : Nat) (l : z≤G) :
    let u := punch G M g
    let i := start G r+G
    Flow.elapsed u (i+z)=30840*(G*r)+15990*G+14850*z ∧
    Flow.distance u (i+z)=45279*(G*r)+23483*G+21796*z := by
  induction z with
  | zero => simpa using center h p r
  | succ z ih =>
    have c := h _ (Nat.mod_lt r p)
    have d := card (w:=g (r%M)) (k:=r) (a:=G+z) (g:=g) (M:=M) rfl
      (show G+z<G+G by omega)
    rw [←Nat.add_assoc,if_neg (by omega)] at d
    obtain ⟨t,w⟩ := ih (by omega)
    dsimp only
    rw [←Nat.add_assoc,Flow.elapsed,Flow.distance,t,w,d,Flow.rate,Flow.size,span]
    constructor <;> omega

theorem oppose (h : ∀s<2*D,g s<G) (p : 0<2*D)
    (x : Row) (k a z : Nat) (l : z≤G) :
    let r := k+2*D*(k/D)
    let i := start G r+G
    tap x (lag G D k a z)=
      Flow.probe x (punch G (2*D) g) (i+z) (G*k+G*r+2*(a+1)) := by
  obtain ⟨t,w⟩ := vacant h p (k+2*D*(k/D)) z l
  dsimp only [tap,lag,spot,marker,entry,slab,stamp,Flow.Paths.join,gap,Flow.probe]
  rw [t,w]
  congr 1 <;> omega

def paced (x : Row) (G D k a j : Nat) :=
  j≤G ∧ (∀z<j,tap x (lag G D k a z)=false) ∧ tap x (lag G D k a j)=true

theorem rear (h : ∀s<2*D,g s<G) (p : 0<2*D)
    (f : Fresh x (punch G (2*D) g) (dividend G D k))
    (e : k/D+g (k%(2*D))+1=2*(a+1)) :
    paced x G D k a (g (k%(2*D))+1) := by
  obtain ⟨u,n,B,w,rfl⟩ := f
  let r := k+2*D*(k/D)
  let i := start G r+G
  let j := g (k%(2*D))+1
  let prog := punch G (2*D) g
  have m : Flow.state prog 0 i=j ∧ Flow.earned prog 0 i=G*r+j := by
    obtain ⟨c,t,_⟩ := middle h p r
    rw [show r%(2*D)=k%(2*D) from Nat.add_mul_mod_self_left _ _ _] at c t
    exact ⟨c,t⟩
  have bound : j≤G := h _ (Nat.mod_lt k p)
  have step (z : Nat) (l : z≤j) :
      tap (Flow.row u n B 0 prog) (lag G D k a z)=(z==j) := by
    have v : z≤Flow.state prog 0 i := by rw [m.1];exact l
    have q := (Flow.screen w prog (i+z)).2.1
    rw [Flow.noGain _ _ _ _ v,Flow.untilZero _ _ _ _ v,m.1,m.2,dividend,
      show G*k+k/D+(G*r+j)=G*k+G*r+2*(a+1) by unfold j;omega] at q
    rw [oppose h p _ _ _ _ (Nat.le_trans l bound),q (G*k+G*r+2*(a+1)) (by unfold credit;omega)]
    by_cases b : z=j
    · rw [b];simp [credit]
    unfold credit
    rw [show (j-z==0)=false by simp;omega,beq_eq_false_iff_ne.mpr b]
    simp
  refine ⟨bound,fun z l => ?_,?_⟩
  · exact (step z (Nat.le_of_lt l)).trans (beq_eq_false_iff_ne.mpr (Nat.ne_of_lt l))
  exact (step j (Nat.le_refl _)).trans (beq_self_eq_true _)

theorem exactRear {z : Nat} (u : paced x G D k a j) (l : paced x G D k a z) : j=z := by
  rcases Nat.lt_trichotomy j z with e|e|e
  · have v := l.2.1 j e;rw [u.2.2] at v;contradiction
  · exact e
  have v := u.2.1 z e;rw [l.2.2] at v;contradiction

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
