import Rule30.CompassBellApertureSevenSoundPortRivetRepriseVisits

/-! Each run of thirteen recycled flags visits every phase of
the stationary clock. Even a prior copy in the same phase as
the delivered one can be missed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)
open Flare.Focus

variable (w : Word) (k n : Nat)

theorem period : (slot w k n).top.period=2^40 := by
  rw [Panel.top,Latch.power,show (slot w k n).data.length=40 by
    change (Fast.raw prog).length=40
    decide +kernel]

private theorem powers (m : Nat) : 2^(12*m)%13=1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem flags (m : Nat) : body (Siren.render (train m))%13=m%13 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : body (Siren.render (train (m+1)))=2484+4096*body (Siren.render (train m)) := by
      rw [train,Siren.more,Siren.render,Siren.letter,Siren.flag]
      simp only [List.cons_append,List.nil_append,body,show false.toNat=0 from rfl,show true.toNat=1 from rfl,train]
      omega
    rw [e]
    omega

theorem residue (m : Nat) :
    Queue.launch (3*copyAt w m) (true::rest m)%13=(m+6)%13 := by
  have e : 3*copyAt w m=12*(3*w.length+7+m)+3 := by unfold copyAt stage delay;omega
  have f : body (true::rest m)=310+512*body (Siren.render (train (m+1))) := by
    unfold rest
    simp only [body,show false.toNat=0 from rfl,show true.toNat=1 from rfl]
    omega
  have h := flags (m+1)
  rw [formula,e,Nat.pow_add,Nat.mul_mod _ _ 13,Nat.mul_mod _ (2^3) 13,powers,f,
    show 1*(2^3%13)%13=8 from rfl]
  omega

theorem phase (m : Nat) :
    tick w k n true (copyAt w m)%13=
      (3*m+5+10*Queue.launch 0 (tape w true))%13 := by
  have g : Queue.launch 0 (tape w true)+elapsed w true (copyAt w m)=
      Queue.launch (3*copyAt w m) (true::rest m) := by
    have a := onTime w m n
    rw [launchTime] at a
    exact a
  have e := residue w m
  rw [←g] at e
  rw [tick,period,Nat.mul_mod,show 2^40%13=3 from rfl]
  omega

theorem full (j r : Nat) :
    ∃m,j≤m ∧ m<j+13 ∧ tick w k n true (copyAt w m)%13=r%13 := by
  let m := j+(9*r+7+Queue.launch 0 (tape w true)+12*j)%13
  refine ⟨m,by unfold m;omega,by unfold m;omega,?_⟩
  rw [phase]
  unfold m
  omega

theorem same (j : Nat) :
    tick w k n true (copyAt w (j+13))%13=tick w k n true (copyAt w j)%13 := by
  rw [phase,phase]
  omega

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
