import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteOutcome
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualRead

/-! A sequence of values obtained at probe visits can fail to be eventually periodic even when every movement of the tested object is periodic. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
open Two.Residue Flow.Silhouette
open Flow.Paths (Point tap)
open Tag.Return.Needle (stamp entry)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i : Nat} {x : Row}

def result (f : Point → Bool) (G d : Nat) (z : Bool) :=
  ∃k j t, First (fun m => f (test G m)) k ∧
    (j≤G ∧ First (fun m => f (code G k m)) j) ∧
    First (fun m => f (Dual.probe G d (action d j) (k%d) k m)) t ∧
    f (Dual.flag G d (action d j) (k%d) k t)=z

def read (f : Point → Bool) (G d n : Nat) (z : Bool) :=
  ∃p,Visit f G d n p ∧ result (Frontier.away f p) G d z

theorem choice (h : Dual.Room M G) (g : Live x M G i) (z : Bool) :
    result (model M G i) G M.d z ↔ Dual.sign M i=z := by
  have a := Dual.raw h g
  obtain ⟨b,c⟩ := checks h g
  have v (n : Nat) :
      First (fun t => model M G i (Dual.probe G M.d (line M i).a (i%M.d) i t)) n ↔
      n=Dual.count M i := earliest fun t l => (b t l).trans (a.1 t l)
  simp only [result,gate h.1 g]
  constructor
  · rintro ⟨k,j,t,e,u,l,q⟩
    subst k
    rw [commandAt h.1 g] at u
    subst j
    rw [(order M i).1,v] at l
    subst t
    rwa [(order M i).1,c,a.2] at q
  intro e
  refine ⟨i,opcode M i+1,Dual.count M i,rfl,(commandAt h.1 g).mpr rfl,?_,?_⟩
  · rw [(order M i).1,v]
  rw [(order M i).1,c,a.2,e]

theorem sequence (h : Dual.Room M G) (g : Live x M G i) (n : Nat) (z : Bool) :
    read (model M G i) G M.d n z ↔ Dual.ReadBit x G M.d n z := by
  rw [Dual.sampled h g]
  constructor
  · rintro ⟨p,w,v⟩
    have l := (Dual.sameVisits h g).mp ((sameVisits h g n p).mp w)
    rw [positioned h.1 g l,choice h (invariant h.1 g l).2] at v
    exact v
  intro e
  obtain ⟨p,w⟩ := total h.1 g n
  refine ⟨p,(sameVisits h g n p).mpr ((Dual.sameVisits h g).mpr w),?_⟩
  rw [positioned h.1 g w,choice h (invariant h.1 g w).2]
  exact e

theorem label (i n : Nat) (z : Bool) :
    read (model Dual.grain 5 i) 5 2 n z ↔ Dual.bitAt i n=z :=
  (sequence (Dual.space true) (seed Dual.grain 5 i) n z).trans (Dual.signalAt i n z)

theorem aperiodic {a b : Nat} (v : 4≤i) (e : a<b) :
    ∃k z,read (model Dual.grain 5 i) 5 2 (a+k) z ∧
      ¬read (model Dual.grain 5 i) 5 2 (b+k) z := by
  obtain ⟨k,t⟩ := Dual.aperiodic v e
  exact ⟨k,_,(label _ _ _).mpr rfl,fun l => t ((label _ _ _).mp l).symm⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
