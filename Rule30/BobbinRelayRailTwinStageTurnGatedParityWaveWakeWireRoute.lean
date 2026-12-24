import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWirePair

/-!
For each higher tap, all lower taps of the same spatial parity admit their paired transfers at one common sampling phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def hop (x : Row) (o : Int) (T i n : Nat) :=
  (address x o T n-address x o T i-2)/2

def Bridge (x : Row) (o : Int) (T i n t : Nat) (b : Bool) :=
  let k := hop x o T i n
  ∃s,s+k=t ∧ ∃j<2^(n+1),∃l<2^(n+1),Passage x o T n i s k j l b

variable {x : Row} {o : Int} {T t n i : Nat}

theorem length (h : Drifted x o T) (l : i<n)
    (q : address x o T i%2=address x o T n%2) :
    let k := hop x o T i n
    0<k ∧ k≤address x o T n ∧
      rise (address x o T i) k=↑(address x o T n)-2 := by
  have w := Write.Face.spaced h l
  dsimp only [hop,rise]
  omega

theorem routed (h : Drifted x o T)
    (u : since x o T (n+1)+address x o T n≤t) :
    ∃s<4,∀i<n,address x o T i%2=address x o T n%2 →
      ∀b,Bridge x o T i n (t+s) b := by
  have p : since x o T (n+1)≤t := by omega
  obtain ⟨s,l,_,w⟩ := Write.physical h p
  refine ⟨s,l,?_⟩
  intro i v q b
  obtain ⟨_,r,g⟩ := length h v q
  let k := hop x o T i n
  have y : t+s-k+k=t+s := by unfold k;omega
  have e := w i v b
  rw [←y] at e
  refine ⟨t+s-k,y,paired h ?_ v g e⟩
  apply Nat.le_trans (since_le (n:=n+1) (Nat.le_succ _))
  unfold k
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
