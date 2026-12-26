import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionGeneric

/-!
Prepare the arithmetic gate, then the bridge program, then the infinite period-three carrier.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def plan (f : Op) (w : Bool) (code : Nat) : Feed := fun i =>
  if i<195 then feedAt f w i else translate code (i-195)

def load (x : Row) (o d : Int) (t : Nat) (f : Op) (w : Bool) (code n : Nat) :=
  mount (issue x o d t (plan f w code) (195+n)) o d (t+(195+n))

variable {x x' : Row} {o d : Int} {t n k : Nat} {u w : Bool} {f g h : Op}

theorem launch (x : Row) (o d : Int) (t : Nat) (f : Op) (w : Bool) (k n : Nat) :
    let y := load x o d t f w k n
    Keeps y x (intercept o d t) ∧ Delivers y o d t (feedAt f w) 195 ∧
      Delivers y o d (t+195) (translate k) n ∧ wall y o d (t+195+n) := by
  intro y
  obtain ⟨a,p⟩ := issues x o d t (plan f w k) (195+n)
  obtain ⟨e,q⟩ := mounted (issue x o d t (plan f w k) (195+n)) o d (t+(195+n))
  have z (i : Nat) (l : i<195+n) : wire y o d (t+i)=plan f w k i := by
    exact (e.pair (by unfold intercept;omega)).trans (p i l)
  refine ⟨a.comp e (by unfold intercept;omega),?_,?_,by rw [Nat.add_assoc];exact q⟩
  · intro i l
    rw [z _ (by omega),plan,if_pos l]
  intro i l
  rw [Nat.add_assoc,z _ (by omega),plan,if_neg (by omega),show 195+i-195=i by omega]

theorem commonLaunch (p : Boundary x x' (intercept o d t) t)
    (e : ∀i<intercept o d t,x i=x' i) (f : Op) (w : Bool) (k n : Nat) :
    ∀i<intercept o d t,load x o d t f w k n i=load x' o d t f w k n i :=
  joinWest (covered p _ _) (issueWest p e _ _) _

def Loaded (x : Row) (o d : Int) (t : Nat) (u v c h : Bool) (n : Nat) :=
  Digits x o d (t+95) u v ∧
  Decoder.Outputs x o d (t+195) u v ∧
  wall x o d (t+195+n) ∧
  EpochFork.Holds (frame x o d (t+195+n+156)) 122 (EpochFork.state c h)

theorem loaded (p : block x o d t=home u) (f : Op) (w : Bool)
    (a : Routes k n g h) :
    let y := load x o d t f w k n
    Loaded y o d t u (f u w) (g u (f u w)) (h u (f u w)) n := by
  intro y
  obtain ⟨e,q,r,z⟩ := launch x o d t f w k n
  have i := (scheduled (n:=20) ((e.face (by omega)).trans p) q).2 0 (by decide)
  obtain ⟨b,c,e',a'⟩ := i
  have eq : b=u ∧ c=f u w := by
    clear a' p
    generalize f u w=h' at *
    cases b <;> cases c <;> cases u <;> cases h' <;> first | exact ⟨rfl,rfl⟩ | contradiction
  rw [eq.1,eq.2] at a'
  have s : Delivers y o d (t+95) clock 100 := by
    intro j l
    rw [Nat.add_assoc,q _ (by omega),feedAt,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),clock,clock,show (95+j-55)%5=j%5 by omega]
  exact ⟨digits a',Decoder.decode a' s,z,crossing a' s r z (a u (f u w))⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
