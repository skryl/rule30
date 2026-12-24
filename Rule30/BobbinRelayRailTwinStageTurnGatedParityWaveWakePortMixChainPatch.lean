import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainArrival

/-!
The release and all earlier nonnegative lanes remain unchanged on fixed periodic backgrounds.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- All initial edits, including an optional second set of fresh data
for the full-degree experiment, are confined to one finite interval. -/
def Perturbed (y x : Row) (N t0 i j d : Nat) :=
  (∃q : Nat,∀k≥q,y (-908-↑k)=band 0 (k+20)) ∧
  (∀a : Int,↑(depth N i j+413+d : Nat)<a → y a=false) ∧
  ∀t≤t0,∀a : Int,0≤a → rail y (origin N) t a=rail x (origin N) t a

variable {x : Row} {o : Int} {T n N r u : Nat}

theorem patch (h : Drifted x o T) (l : 1≤N) (g : pause N n (address x o T n)≤u)
    (r : Nat) (c : Bool) (w : Tape) (b : Bool) (f : Plan) (m : Nat) (z p : Tape) (k : Nat) :
    let y := runAt x o T n N r u c w b f m
    let H := head (origin N) (address x o T n) (date N r+u)
    Perturbed (edit y H z p k) (input x o T n N r w b c) N (date N r) 1 (rear b) (Port.edge x o T n) := by
  intro y H
  let d := address x o T n
  let a := intercept (origin N) d (date N r+u)
  let i := input x o T n N r w b c
  have s := installed h l (fits b l) (cost b) n r w c
  have M (q : Int) (e : q<line a (length m) ∨ a≤q) : y q=i q :=
    confined _ _ _ _ _ _ _ _ e
  have j : H=a-7 := by unfold H head a intercept d;omega
  have bnd : a+2*↑(date N r)≤ -908 := (separation g r).1
  refine ⟨⟨48*release N+(-a).toNat+2*(length m+k)+10,?_⟩,?_,?_⟩
  · intro q v
    rw [finite _ _ _ _ _ _ (Or.inl (by unfold line;omega)),M _ (Or.inl (by unfold line;omega))]
    exact s.1 q (by omega)
  · intro q v
    rw [finite _ _ _ _ _ _ (Or.inr (by omega)),M _ (Or.inr (by omega))]
    exact s.2.1 _ v
  intro t v q e
  have o' : ↑t+H≤origin N-↑t+q := by unfold origin;omega
  unfold rail
  refine (untouched y H z p k t _ o').trans ?_
  have t' : a+↑t≤origin N-↑t+q := by unfold origin;omega
  apply eastCone (z:=a-1)
  · intro z l
    exact M _ (Or.inr (by omega))
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
