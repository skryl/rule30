import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceLanes

/-!
The encoded Toffoli table with simultaneous outputs for both controls and the updated target, on every pair of lower taps of every target.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Toffoli (x : Row) (o : Int) (T n t i j : Nat) :=
  ∃w p q c,∀a b z : Bool, ∃k<2^(n+1),
    let r := t+4*k
    let d := address x o T n
    Panel (read x o T r) w n i j (a ^^ p) (b ^^ q) ∧
    Gate x o d r (c ^^ (a && b)) (c ^^ z) ∧
    Panel (nextRow x o T r) (fun k => !w k) n i j (a ^^ (!p)) (b ^^ (!q)) ∧
    rail x o (r+1) d=((a && b) ^^ z) ∧
    nextRow x o T r n=(!(c ^^ z))

variable {x : Row} {o : Int} {T t n i j : Nat}

theorem realize (h : Drifted x o T) (l : settledAt x o T n≤t)
    (u : i<n) (v : j<n) (r : Family x o T n t i j) :
    Toffoli x o T n t i j := by
  obtain ⟨w,p,q,c,z⟩ := r
  refine ⟨w,p,q,c,?_⟩
  intro a b y
  obtain ⟨k,g,m,d,f⟩ := z a b y
  have e : settledAt x o T n≤t+4*k := by omega
  refine ⟨k,g,m,d,preserve h e u v m,f,?_⟩
  rw [outputs h e n (Nat.le_refl _),read,d.2.2.1]

theorem machine (h : Drifted x o T) (l : settledAt x o T n≤t) :
    ∃s<4,∀i<n,∀j<n,i≠j → Toffoli x o T n (t+s) i j := by
  have a : since x o T (n+1)≤t := by unfold settledAt at l;omega
  obtain ⟨s,k,z⟩ := shared h a
  exact ⟨s,k,fun _ u _ v y => realize h (by omega) u v (z _ u _ v y)⟩

theorem oneOrbit (N j : Nat) (v : j≤N) (l : j≠0) (c : Bool) :
    let x := launch N 1 j c []
    let o := origin N
    let T := release N
    ∀n : Nat,∀t≥settledAt x o T n,∃s<4,
      ∀i<n,∀k<n,i≠k → Toffoli x o T n (t+s) i k := by
  intro x o T n t u
  exact machine (x:=x) (o:=o) (T:=T) (n:=n) (drivenBit v l c) u

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
