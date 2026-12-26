import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionTilt

/-!
Let the pair settle over a variable number of full previous cycles before the period-three release.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def onset (m : Nat) := 195+20*m

def longPlan (f : Op) (w : Bool) (k m : Nat) : Feed := fun i =>
  if i<onset m then feedAt f w i else translate k (i-onset m)

def precharge (x : Row) (o d : Int) (t : Nat) (f : Op) (w : Bool) (k m : Nat) :=
  mount (issue x o d t (longPlan f w k m) (onset m+44)) o d (t+(onset m+44))

def Installed (x : Row) (o d : Int) (t : Nat) (u v c h : Bool) (k m : Nat) :=
  let s := t+onset m
  Digits x o d (t+95) u v ∧ Decoder.Outputs x o d (t+195) u v ∧
  Prefix x o d s width (expanded u v) ∧ Delivers x o d s (translate k) 44 ∧
  wall x o d (s+44) ∧ EpochFork.Holds (frame x o d (s+44+156)) 122 (EpochFork.state c h)

variable {x : Row} {o d : Int} {t k m : Nat} {u v c b : Bool} {f g h : Op}

theorem ignite (x : Row) (o d : Int) (t : Nat) (f : Op) (w : Bool) (k m : Nat) :
    let y := precharge x o d t f w k m
    Keeps y x (intercept o d t) ∧ Delivers y o d t (feedAt f w) (onset m) ∧
      Delivers y o d (t+onset m) (translate k) 44 ∧ wall y o d (t+onset m+44) := by
  intro y
  obtain ⟨a,p⟩ := issues x o d t (longPlan f w k m) (onset m+44)
  obtain ⟨e,q⟩ := mounted (issue x o d t (longPlan f w k m) (onset m+44)) o d (t+(onset m+44))
  have z (i : Nat) (l : i<onset m+44) : wire y o d (t+i)=longPlan f w k m i := by
    exact (e.pair (by unfold intercept;omega)).trans (p i l)
  refine ⟨a.comp e (by unfold intercept;omega),?_,?_,by rw [Nat.add_assoc];exact q⟩
  · intro i l
    rw [z _ (by omega),longPlan,if_pos l]
  intro i l
  rw [Nat.add_assoc,z _ (by omega),longPlan,if_neg (by omega),show onset m+i-onset m=i by omega]

theorem initialPair (p : block x o d t=home u) (q : Delivers x o d t (feedAt f b) (95+5*20)) :
    Fits x o d (t+95) 27 (record u (f u b)) := by
  obtain ⟨j,c,e,r⟩ := (scheduled (n:=20) p q).2 0 (by decide)
  have eq : j=u ∧ c=f u b := by
    generalize f u b=h' at e ⊢
    cases j <;> cases c <;> cases u <;> cases h' <;> first | exact ⟨rfl,rfl⟩ | contradiction
  rw [eq.1,eq.2] at r
  exact r

theorem setUp (p : block x o d t=home u) (q : Delivers x o d t (feedAt f b) (onset m))
    (r : Delivers x o d (t+onset m) (translate k) 44) (z : wall x o d (t+onset m+44))
    (a : Routes k 44 g h) (l : 6153≤m) :
    Installed x o d t u (f u b) (g u (f u b)) (h u (f u b)) k m := by
  have a' := initialPair (f:=f) (b:=b) p (fun i j => q i (by unfold onset;omega))
  have s : Delivers x o d (t+95) clock (20*(m+5)) := by
    intro j l
    rw [Nat.add_assoc,q _ (by unfold onset;omega),feedAt,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),clock,clock,show (95+j-55)%5=j%5 by omega]
  have G := charged a' s (by omega)
  have J := original (k:=m) a' (fun i l => s i (by omega))
  have K := offset s m 100 (by omega)
  rw [show t+95+20*(m+5)=t+onset m by unfold onset;omega] at G
  refine ⟨digits a',Decoder.decode a' (fun i l => s i (by omega)),G,r,z,?_⟩
  rw [show t+onset m=t+95+20*m+100 by unfold onset;omega] at r z ⊢
  exact crossing (n:=44) (k:=k) (t:=t+95+20*m) (u:=u) (v:=f u b) (c:=g u (f u b)) (h:=h u (f u b)) J K r z (a u (f u b))

theorem primed (p : block x o d t=home u) (f : Op) (w : Bool)
    (a : Routes k 44 g h) (l : 6153≤m) :
    let y := precharge x o d t f w k m
    Installed y o d t u (f u w) (g u (f u w)) (h u (f u w)) k m := by
  intro y
  obtain ⟨e,q,r,z⟩ := ignite x o d t f w k m
  exact setUp ((e.face (by omega)).trans p) q r z a l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
