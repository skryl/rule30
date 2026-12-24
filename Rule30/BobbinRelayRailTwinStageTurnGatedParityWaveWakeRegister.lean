import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeDrive

/-!
A single launch with a positive rear payment and front one supplies every finite binary word at all widths, cycling once every four times two to the width ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T : Nat}

theorem output (h : Drifted x o T) (m : Nat) :
    let d := address x o T m
    let p := period m
    let t := readyAt x o T m
    m<d ∧ d≤budget p ∧
    (∀i<d,probe x o T p i=false) ∧ probe x o T p d=true ∧
    Toggle x o d t p ∧ Regular x o d t (2*p) ∧
    (∀q : Nat, 0<q → q<2*p → ∀s,¬Regular x o d s q) := by
  have w := taps h m
  obtain ⟨_,_,a,b⟩ := selected (p:=period m) h (Nat.pow_pos (by decide))
    (by rw [interval];omega)
  exact ⟨deep h m,w.2.1,b,a,w.2.2.2,restored w.2.2.2,fun _ u v =>
    exactPeriod w.2.2.2 u v⟩

theorem register (h : Drifted x o T) (n t : Nat) (l : since x o T n≤t) :
    let value := fun k => read x o T (t+4*k)
    (∀w : Tape,∃k<2^n,∀i<n,value k i=w i) ∧
    (∀j k,j<k → k<j+2^n → ∃i<n,value j i≠value k i) ∧
    (∀k,∀i<n,value (k+2^n) i=value k i) := by
  refine ⟨cover h l,distinct h l,?_⟩
  intro k i a
  dsimp only
  rw [Nat.mul_add,←Nat.add_assoc]
  exact cycle h (Nat.le_trans l (Nat.le_add_right _ _)) i a

theorem allWidths (N j : Nat) (v : j≤N) (l : j≠0) (c : Bool) :
    let x := launch N 1 j c []
    let o := origin N
    let T := release N
    ∀n : Nat,∃s,∀t≥s,∀w : Tape,∃k<2^n,
      ∀i<n,read x o T (t+4*k) i=w i := by
  have h : Drifted (launch N 1 j c []) (origin N) (release N) := drivenBit v l c
  intro x o T n
  exact ⟨since x o T n,fun _ a => cover h a⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
