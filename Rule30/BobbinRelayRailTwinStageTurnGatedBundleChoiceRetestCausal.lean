import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestRead
import Rule30.BobbinRelayRecPhysical

/-!
A one-site diagnostic. Override only the fresh test and the first
selector's result follows that replacement. Ordinary runs have no edits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Retest

variable {x s : Tape} {n i j B m k r d : Nat} {a b : Bool}

def edited (x : Tape) (n m : Nat) (b : Bool) :=
  replace (passes x (depth m)) (cut n m+19) b

theorem force (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (b : Bool) (k : Nat) :
    At (passes (edited x n m b) 1) (cut n m+104+1687*k)
      (Flip.line b ((11+b.toNat)*k)) := by
  obtain ⟨h,t⟩ := ready p l v
  have w := Flip.Reset.force h.rear t b
  dsimp only at w
  rw [(rewind x m).1] at w
  obtain ⟨f,_⟩ := turn w.1 w.2 k
  rw [Nat.zero_add] at f
  exact f

theorem translated (x : Tape) (n t p : Nat) (b : Bool) (u : Nat) (r : Int) :
    Rule30.run (Rec.trial (Double.config x n) t (↑t-↑p) b) u r=
      Rule30.run (Rec.trial (RingScan.row x) t (↑t-↑(n+407+p : Nat)) b) u
        (r-↑(n+407 : Nat)) := by
  induction u generalizing r with
  | zero =>
    rw [Rule30.run,Rule30.run,Rec.trial,Rec.trial,Double.translate]
    split <;> split <;> first | rfl | omega
  | succ u ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show r-1-↑(n+407 : Nat)=r-↑(n+407 : Nat)-1 by omega,
      show r+1-↑(n+407 : Nat)=r-↑(n+407 : Nat)+1 by omega]

theorem causal (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (u : n+7011≤d) (b : Bool) :
    let t := event d m
    let w := time d m 1 0
    let y := Rec.trial (Double.config x n) t (↑t-↑(port m)) b
    t<w ∧ Rule30.run y (w-t) (↑w-↑(ray m 1))=(!b) := by
  let z := Rec.edited x (cut n m+19) (event d m) b
  let q := n+407+ray m 1
  have bound : q<room d m := by unfold q ray room;omega
  have depthOK : depth m+(1+(15*(11*1+0)+1))≤room d m := by unfold depth room;omega
  have same : ∀i<room d m,z i=edited x n m b i := by
    intro i hi
    simp only [z,Rec.edited,event,edited,replace,observe x (room d m) (depth m) i (by omega) hi]
  have h := Rec.elapsed z (room d m) (room d m+1+1687*1) (depth m)
    (1+(15*(11*1+0)+1)) q depthOK (by omega) bound
  have f := strip (force p l v b 1)
  rw [show cut n m+104+1687*1=q+1 by unfold cut q ray;omega] at f
  have g := rear_sample (r:=11*1+0) f (by omega)
  have e : (11*1+0==(11+b.toNat)*1)=(!b) := by cases b <;> rfl
  rw [e] at g
  dsimp only
  refine ⟨h.1,?_⟩
  rw [translated,show n+407+port m=cut n m+19 by unfold port cut;omega,
    show (↑(time d m 1 0) - ↑(ray m 1) - ↑(n+407 : Nat) : Int) =
      ↑(time d m 1 0)-↑q by unfold q;omega]
  have psite := Rec.placed x (cut n m+19) (event d m) b (time d m 1 0) q
    (Nat.le_of_lt h.1)
  refine psite.symm.trans (h.2.trans ?_)
  rw [Rec.equalPasses same _ _ bound,passes_add]
  exact g

end Retest

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
