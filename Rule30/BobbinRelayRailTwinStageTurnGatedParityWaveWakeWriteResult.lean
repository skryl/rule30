import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteControl

/-!
On one fixed launch every generated tap is controlled by all the earlier bits in a single common sampling phase for that tap. No later action is supplied by the sampling procedure.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T t n : Nat}

theorem truthTable (h : Drifted x o T) (u : since x o T (n+1)≤t) (k : Nat) :
    (∀i<n,Table x o T t (k+2^n) i=Table x o T t k i) ∧
    line x o T n t (k+2^n)=line x o T n t k ∧
    Table x o T t (k+2^n) n=(!Table x o T t k n) := by
  have p := (taps h n).2.2.2
  have l := ready u n (by omega)
  have b : readyAt x o T n≤t+4*k := by omega
  have q := roll h b
  have w := reverse (actual (p (t+4*k) b).2) p b
  rw [show t+4*k+period n=t+4*(k+2^n) by rw [interval,Nat.mul_add,Nat.add_assoc]] at q w
  exact ⟨q.1,w.2.1,q.2⟩

theorem physical (h : Drifted x o T) (u : since x o T (n+1)≤t) :
    ∃s<4,parity (line x o T n (t+s)) (2^n)=true ∧
      ∀i<n,∀b,Input x o T n (t+s) i b := by
  have p := (taps h n).2.2.2
  have l := ready u n (by omega)
  have e : Toggle x o (address x o T n) (readyAt x o T n) (4*2^n) := by
    rw [←interval];exact p
  obtain ⟨s,a,b⟩ := phase e l
  refine ⟨s,a,b,access h ?_ (by omega) b⟩
  rw [since] at u
  omega

theorem recurring (N j : Nat) (v : j≤N) (l : j≠0) (c : Bool) :
    let x := launch N 1 j c []
    let o := origin N
    let T := release N
    ∀n : Nat,∀t≥since x o T (n+1),
      ∃s<4,parity (line x o T n (t+s)) (2^n)=true ∧
        ∀i<n,∀b,Input x o T n (t+s) i b := by
  intro x o T n t u
  exact physical (x:=x) (o:=o) (T:=T) (n:=n) (drivenBit v l c) u

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
