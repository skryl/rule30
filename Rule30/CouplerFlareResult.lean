import Rule30.CouplerFlareHistory

/-! The unedited gate is exactly selective in first-arrival time
among all changes to the four generated taps. The alarm used by the
two legitimate inputs only detects a double zero, with no deadline. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

def values (n : Nat) (y : Row) : Word :=
  [y (site n+189),y (site n+188),y (site n+186),y (site n+183)]

def pattern (f : Fault) : Word :=
  [f.val.testBit 0,!(f.val.testBit 1),!(f.val.testBit 2),f.val.testBit 3]

variable (n : Nat) (f : Fault)

theorem actual : values n (run (board n true) 170)=Siren.flag := by
  obtain ⟨a,b,c,d⟩ := taps n
  have h := (written n).2
  rw [pins,a,b,c,d] at h
  rw [show site n+19+↑(170:Nat)=site n+189 by omega,
    show site n+18+↑(170:Nat)=site n+188 by omega,
    show site n+16+↑(170:Nat)=site n+186 by omega,
    show site n+13+↑(170:Nat)=site n+183 by omega] at h
  exact h

theorem replaced : values n (trial n f)=pattern f := by
  have h := actual n
  simp only [values,Siren.flag,List.cons.injEq] at h
  simp only [values,trial,change,h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  rw [show (site n+189-site n).toNat=189 by omega,
    show (site n+188-site n).toNat=188 by omega,
    show (site n+186-site n).toNat=186 by omega,
    show (site n+183-site n).toNat=183 by omega]
  simp [support,pattern]

theorem complete (a b c d : Bool) : ∃ f : Fault,values n (trial n f)=[a,b,c,d] := by
  let index (u v w z : Bool) : Fault :=
    ⟨(u.toNat+2*(!v).toNat+4*(!w).toNat+8*z.toNat)%16, Nat.mod_lt _ (by decide)⟩
  have h : ∀ u v w z : Bool,pattern (index u v w z)=[u,v,w,z] := by
    unfold index;decide +kernel
  exact ⟨_,(replaced n _).trans (h a b c d)⟩

theorem unique : detectsFirst (branch n f) (1259+26*n) ↔ values n (trial n f)=Siren.flag := by
  rw [timing,replaced]
  revert f
  decide +kernel

theorem result :
    let x := (code n).row [true]
    Resend.arrival (run x 20) (site n) ∧ ¬Port.pulse (run x 20) (site n) ∧
    Port.Rest (run x 22) (site n) ∧ Resend.opened x (site n) 2 ∧
    values n (run x 170)=Siren.flag ∧
    Port.firstPulse x (site n) 1230 ∧
    Column.Heartbeat.breaks x (1260+26*n) ∧
    (∀ j,¬Resend.arrival (run ((code n).row [false]) j) (site n)) := by
  dsimp only
  rw [placed,placed]
  exact ⟨(missed n).1,(missed n).2.2.1,(missed n).2.2.2,openGate n _ (by decide) (by decide),
    actual n,catchAt n,heartbeat n,never n⟩

end Rule30.Coupler.FlareMark
