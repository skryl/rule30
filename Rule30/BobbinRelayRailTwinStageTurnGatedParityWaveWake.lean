import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveResult

/-!
A disagreement with the unperturbed westward wave persists forever. The next two lanes to the west remain periodic.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A branch of the arithmetic machine which changes the next bit of
the period-28 background. -/
def Drifted (x : Row) (o : Int) (T : Nat) :=
  west x o T=band T ∧ rail x o T 1≠band T 27

variable {x : Row} {o : Int} {T t : Nat}

theorem extend (t : Nat) : band (t+1) 27=(band t 1 ^^ band t 27) := by
  rw [←advance,drift,rotation t (27+2) 1 (by decide),
      rotation t (27+1) 0 (by decide),(clock t).1,Bool.false_or]

theorem drifted (h : Drifted x o T) (l : T≤t) : Drifted x o t := by
  induction l with
  | refl => exact h
  | @step t _ ih =>
    refine ⟨block ih.1 1,?_⟩
    rw [signal ih.1,extend]
    exact mt Bool.xor_right_inj.mp ih.2

theorem sustained (h : Drifted x o T) (l : T≤t) :
    rail x o t 1≠band t 27 ∧ (∀n : Nat,rail x o t (-↑n)=band t n) :=
  ⟨(drifted h l).2,fun n => congrFun (drifted h l).1 n⟩

def Regular (x : Row) (o d : Int) (T p : Nat) :=
  ∀t≥T,rail x o (t+p) d=rail x o t d

def Toggle (x : Row) (o d : Int) (T p : Nat) :=
  ∀t≥T,rail x o (t+p) d=(!rail x o t d) ∧ rail x o t (d-1)=false

theorem start (h : Drifted x o T) (p : Nat) (a : p%4=0) :
    Regular x o (-1) T p ∧ Regular x o 0 T p := by
  have w (i : Nat) : Regular x o (-↑i) T p := by
    intro t l
    rw [(sustained h (by omega : T≤t+p)).2,(sustained h l).2,phase (t+p),
      show (t+p)%4=t%4 by omega,←phase t]
  exact ⟨w 1,w 0⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
