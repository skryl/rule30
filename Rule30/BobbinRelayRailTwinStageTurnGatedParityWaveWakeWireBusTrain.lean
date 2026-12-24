import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusSelect

/-!
An unbounded choice of ranks sharing a lane and phase, with every finite prefix realized.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write.Face

/-- Gates on two adjacent characteristics. A single comparison row
serves for the entire selected lane of each frame. -/
def Train (x : Row) (o : Int) (T t n p r : Nat) :=
  (∀k,Frame x o T t k n) ∧
  (∀k,∀i≤n,Fresh x o T t k i) ∧
  (∀k,∀i≤n,lane x o T i=p →
    let a := front o t k p
    Pins (flipAt x a) a (date x o T t k i)
      (!(incoming x o T t k i)) (operand x o T t k i) (!(emitted x o T t k i))) ∧
  (∀δ,∀w : Tape,∃k<2^(n+1),∀i<n+1,draw x o T t δ k i=w i) ∧
  (∀k,∀i≤n,∀j<i,lane x o T j=lane x o T i →
    let m := hop x o T j i
    date x o T t k j+1+m=date x o T t k i ∧ 0<m ∧
    incoming x o T t k i=(emitted x o T t k j ^^
      mask x o (date x o T t k j+1) (address x o T j) m)) ∧
  (∀m≤n,Odd x o T m r →
    ∀i<m,∀j<m,i≠j → ∀δ,Conditional x o T t m i j δ)

variable {x : Row} {o : Int} {T t n : Nat}

theorem earlier {i : Nat} (g : i≤n) : settledAt x o T i≤settledAt x o T n := by
  have a : since x o T (i+1)≤since x o T (n+1) := since_le (x:=x) (o:=o) (T:=T) (Nat.succ_le_succ g)
  have b : period i≤period n :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right g 2)
  unfold settledAt
  omega

theorem train (h : Drifted x o T) (l : settledAt x o T n≤t) (p r : Nat) :
    Train x o T (4*t+r) n p r := by
  have u : settledAt x o T n≤4*t+r := by omega
  have v := readySince u
  refine ⟨frame h u,fun k i g => fresh h (ready v i (by omega)) k,
    fun k => splice (frame h u k) p,covers h v,?_,?_⟩
  · intro k i _ j b z
    have w := geometry h b z (4*t+r) k
    exact ⟨w.1,w.2.1,feed h b z _ _⟩
  intro m a w i b j c d δ
  exact conditional h (Nat.le_trans (earlier a) u) (w t (Nat.le_trans (earlier a) l))
    b c d δ

theorem chain (h : Drifted x o T) :
    ∃p<2,∃r<4,(∀u,∃n,u<n ∧ lane x o T n=p ∧ Odd x o T n r) ∧
      ∀n,∀t≥settledAt x o T n,Train x o T (4*t+r) n p r := by
  obtain ⟨p,b,r,c,w⟩ := joint h
  exact ⟨p,b,r,c,w,fun _ _ l => train h l p r⟩

theorem oneOrbit (N j : Nat) (v : j≤N) (l : j≠0) (c : Bool) :
    let x := launch N 1 j c []
    let o := origin N
    let T := release N
    ∃p<2,∃r<4,(∀u,∃n,u<n ∧ lane x o T n=p ∧ Odd x o T n r) ∧
      ∀n,∀t≥settledAt x o T n,Train x o T (4*t+r) n p r := by
  intro x o T
  exact chain (x:=x) (o:=o) (T:=T) (drivenBit v l c)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
