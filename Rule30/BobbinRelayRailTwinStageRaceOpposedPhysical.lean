import Rule30.BobbinRelayRailTwinStageRaceOpposedSound

/-!
The initial placement puts every control gate at site 2. Its two
consecutive values and the eventual underflow sample use coordinates
that do not depend on either of the two operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def shift (x : Row) (n : Nat) : Row := fun i => x (i-↑n)
def setup (a b : Bool) (k m r : Nat) :=
  shift (row (input a b k m r down)) (cut k m)
def watch (j : Nat) : Int := -202-541*↑j

theorem shifted (x : Row) (n t : Nat) (p : Int) :
    Rule30.run (shift x n) t p=Rule30.run x t (p-↑n) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show p-1-↑n=p-↑n-1 by omega,show p+1-↑n=p-↑n+1 by omega]

theorem shiftedTrial (x : Row) (n : Nat) (v : Bool) :
    Rec.trial (shift x n) 2 2 v=shift (Rec.trial x 2 (2-↑n) v) n := by
  funext i
  change (if i=2 then v else Rule30.run (shift x n) 2 i)=
    (if i-↑n=2-↑n then v else Rule30.run x 2 (i-↑n))
  rw [shifted]
  simp only [show i-↑n=2-↑n ↔ i=2 by omega]

variable {k m r j : Nat}

theorem control (l : r≤m) (a b : Bool) (k : Nat) :
    let x := setup a b k m r
    x 1=true ∧
    Rule30.run x 1 2=(back b k m r==0) ∧
    Rule30.run x 2 2=(back b k m r != 0) ∧
    ∀p : Int, p<2 → Rule30.run x 2 p=arm true down (2-p).toNat := by
  obtain ⟨u,e⟩ := generated l a b k down
  obtain ⟨v,w⟩ := written (joint l a b k down) (material a b k m r down)
  dsimp only [setup]
  have hn := large k m
  refine ⟨?_,?_,?_,?_⟩
  · rw [shift,RingScan.row,if_neg (by omega),show (-((1:Int)-↑(cut k m))).toNat=Turn.last k m by
      unfold cut;omega]
    exact u
  · rw [shifted,show (2:Int)-↑(cut k m)=1-↑(Turn.last k m) by unfold cut;omega]
    exact e
  · rw [←run_eq] at v
    rw [shifted]
    simpa only [atTime,Cascade.frame,Int.zero_add] using v
  · intro p lt
    have z := congrFun w ((1-p).toNat)
    rw [drop,drop,←run_eq] at z
    rw [shifted,show p-↑(cut k m)=↑(2:Nat)-↑(cut k m+1+((1-p).toNat)) by omega]
    rw [show 1+((1-p).toNat)=(2-p).toNat by omega] at z
    simpa only [atTime,Cascade.frame,Int.zero_add] using z

theorem natural (l : r≤m) (a b : Bool) (k : Nat) (t : j≤outcome a b k m r) :
    Rule30.run (setup a b k m r) (sample j) (watch j)=(j==outcome a b k m r) := by
  rw [setup,shifted,show watch j-↑(cut k m)=site (cut k m) j by unfold watch site;omega]
  exact audible (large k m) (room a k m r) (joint l a b k down) (material a b k m r down) t

theorem intervention (l : r≤m) (a b : Bool) (k : Nat) (v : Bool)
    (t : j≤selected (front a k m r) a v) :
    Rule30.run (Rec.trial (setup a b k m r) 2 2 v) (sample j-2) (watch j)=
      (j==selected (front a k m r) a v) := by
  rw [setup,shiftedTrial,shifted,
    show watch j-↑(cut k m)=site (cut k m) j by unfold watch site;omega]
  exact diagnostic (large k m) (room a k m r) (joint l a b k down)
    (material a b k m r down) v t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
