import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideRead

/-!
One unary adder and divider family on fixed exteriors. A separate
compact binary pair matches the direct forward replay.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Divide

variable {n B i j k r a d : Nat} {f : Tape → Tape}

def initial (i a d k : Nat) :=
  row (Reread.exactTape (k+d) i (encode d k a))
    (Reread.sizeAt (k+d) i (encode d k a)) d (k+d)

def zone (d k : Nat) := Reread.budget (k+d)+span (d+1)*(k+d)

theorem shared (u : i≤k) (v : a≤k) (d : Nat) :
    let y := initial i a d k
    let B := Reread.bias (k+d)
    (∀m b,y (-↑(1543+1687*m+b : Nat))=Repeat.unscan Double.phase material b) ∧
    (∀z>↑(zone d k),y z=false) ∧
    (∀r≤i+a/(d+1),
       let t := countTime B d k r
       Rule30.run y t (↑t+↑(span (d+1)*d : Nat)+408)=(r != i+a/(d+1))) ∧
    (∀r≤d,pin y d r=true ↔ a%(d+1)=r) := by
  have p := Chain.square (N:=k+d) (i:=i) (j:=encode d k a)
    (by omega) (by unfold encode;omega)
  have g := cycle p d (k+d) (layout material)
  refine ⟨Choice.common g,?_,fun _ l => front p v l,fun _ l => residue p v l⟩
  intro z l
  have h := (Reread.sized (N:=k+d) (i:=i) (j:=encode d k a)
    (by omega) (by unfold encode;omega)).1
  rw [initial,row,Double.config,RingScan.row,if_pos (by unfold zone at l;unfold edge;omega)]

/-- Every residue has a fixed local output cell. The command slots
are indexed in increasing time, while the stages run in reverse order. -/
theorem oneHot (u : i≤k) (v : a≤k) (d : Nat) :
    let y := initial i a d k
    pin y d (a%(d+1))=true ∧
    ∀r≤d,pin y d r=true → r=a%(d+1) := by
  have t := (shared u v d).2.2.2
  have h := Nat.mod_lt a (show 0<d+1 by omega)
  exact ⟨(t _ (by omega)).mpr rfl,fun _ l e => ((t _ l).mp e).symm⟩

theorem diagonal (v : a≤k) (u : k+d≤32) :
    Supports (Reread.tape false false 1 0 (32-encode d k a)) (Reread.depthAt 1 0)
      (788-(k+d)) a (encode d k a) := by
  intro s
  have t := Reread.prepared false false 1 0 (32-encode d k a)
    (by change 32-encode d k a≤32;omega) s
  change Reread.Ready _ _ (189+(32-encode d k a)+567) (32-(32-encode d k a)) false _ at t
  rw [show 189+(32-encode d k a)+567=788-(k+d)+a by unfold encode;omega,
      show 32-(32-encode d k a)=encode d k a by unfold encode;omega] at t
  exact t

theorem compact (b : Bool) :
    let y := row (Reread.tape false b 1 0 31) (Reread.depthAt 1 0) 1 3
    Rule30.run y 1 278=(!b) ∧ Rule30.run y 2881 26641=b ∧
    Rule30.run y 52453 76344=(!b) := by
  let a := if b then 1 else 2
  have p : Supports (Reread.tape false b 1 0 31) (Reread.depthAt 1 0) 787 0 (encode 1 2 a) := by
    cases b <;> exact Chain.compact _
  have z : a≤2 := by unfold a;split <;> decide
  have x := residue p z (r:=0) (by decide)
  have y := residue p z (r:=1) (by decide)
  have w := front p z (r:=0) (by omega)
  unfold a at x y w
  cases b
  · exact ⟨x.mpr (by decide),Bool.eq_false_iff.mpr (fun e => (by decide : ¬ 2%2=1) (y.mp e)),w⟩
  exact ⟨Bool.eq_false_iff.mpr (fun e => (by decide : ¬ 1%2=0) (x.mp e)),y.mpr (by decide),w⟩

end Divide

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
