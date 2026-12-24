import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorClock

/-!
Infinitely many geometrically disjoint local NOR units on a single arithmetic launch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- One fixed register offset, with its physical truth table and the
law connecting operations at successive dates. -/
def Station (x : Row) (o : Int) (T i : Nat) :=
  let d : Int := address x o T i
  let r := readyAt x o T i
  let p := period i
  let m := mode x o d r p
  Recurrent x o d r p m ∧ Powered x o d r p m

variable {x : Row} {o : Int} {T : Nat}

theorem station (h : Drifted x o T) (i : Nat) : Station x o T i := by
  have z : Toggle x o (address x o T i) (readyAt x o T i) (period i) :=
    (taps h i).2.2.2
  simp only [Station,interval] at z ⊢
  have w : 0<4*2^i := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact ⟨complete z w,powered z w⟩

theorem disjoint (h : Drifted x o T) (i j : Nat) (v : i<j) :
    address x o T (3*i)+8<address x o T (3*j) := by
  have a := Write.Face.spaced h (show 3*i<3*i+1 by omega)
  have b := Write.Face.spaced h (show 3*i+1<3*i+2 by omega)
  have c := Write.Face.spaced h (show 3*i+2<3*j by omega)
  omega

theorem oneOrbit (N j : Nat) (v : j≤N) (l : j≠0) (c : Bool) :
    let x := launch N 1 j c []
    let o := origin N
    let T := release N
    (∀i,Station x o T i) ∧
    ∀i k,i<k → address x o T (3*i)+8<address x o T (3*k) := by
  intro x o T
  have h : Drifted x o T := drivenBit v l c
  exact ⟨station h,disjoint h⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
