import Rule30.DoubleRelayBobbinTrackMirrorTape
import Rule30.DoubleRelayBobbinTrackShared
import Rule30.WatchHeadCanalUnisonPhasePad

/-! An arbitrary periodic phase and eastern history cannot distinguish these two genuine input counter choices. The quiet diagram contains an entire translated copy of the positive diagram. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Queue.Diagonal (eastern)

theorem later {a b : Nat} (h : a<b) :
    Queue.body (tape b a)<Queue.body (tape a b) := by
  have l := (balance_tapes (M:=1) (Nat.le_of_lt h) (by omega)).1.2
  refine Nat.lt_of_le_of_ne l ?_
  intro e
  have k : board b a=board a b := by
    have z := Queue.nested Latch.Script.program _ _ l
    rw [e,Nat.sub_self,Nat.mul_zero,Ruler.origin] at z
    exact z
  have c := (faithful a b).mpr (Nat.le_of_lt h)
  rw [←k] at c
  exact Nat.not_le_of_gt h ((faithful b a).mp c)

/-- Only M+1 possible exponents are needed. The actual records are
never enumerated by the proof. -/
theorem collision (k M : Nat) (h : 0<M) :
    ∃a b,k≤a ∧ a<b ∧ b≤k+M ∧ shade a%M=shade b%M := by
  apply Classical.byContradiction
  intro d
  let f : Nat → Fin M := fun i => ⟨shade (k+i)%M,Nat.mod_lt _ h⟩
  apply Queue.Tower.Sentry.Canal.Unison.Phase.finitePigeon M f
  intro i u j v e
  have t : shade (k+i)%M=shade (k+j)%M := congrArg Fin.val e
  by_cases y : i<j
  · exact False.elim (d ⟨k+i,k+j,by omega,by omega,by omega,t⟩)
  by_cases z : j<i
  · exact False.elim (d ⟨k+j,k+i,by omega,by omega,by omega,t.symm⟩)
  omega

structure Twin (k M a b D : Nat) : Prop where
  deep : k≤a
  ordered : a<b
  bounded : b≤k+M
  halting : halts a b
  quiet : ¬halts b a
  equal : (tape b a).length=(tape a b).length
  early : (tape b a).take k=(tape a b).take k
  east : eastern k (board b a)=eastern k (board a b)
  delay : 0<D
  phase : M∣D
  copy : Ruler.frame (board b a) D=board a b

theorem shadow (k M : Nat) (h : 0<M) : ∃a b D,Twin k M a b D := by
  obtain ⟨a,b,u,v,w,s⟩ := collision k M h
  have e := balance_tapes (Nat.le_of_lt v) s
  have p := before (Nat.le_of_lt v) u
  obtain ⟨i,D,l,g,t⟩ := Shared.forward Latch.Script.program e.2 p (later v)
  exact ⟨a,b,D,u,v,w,(decides ..).mpr (Nat.le_of_lt v),
    fun r => Nat.not_le_of_gt v ((decides ..).mp r),e.1.1,p,i,l,g,t⟩

variable {k M a b D : Nat} (e : Twin k M a b D)
include e

theorem Twin.same (t : Nat) :
    (D+t)%M=t%M ∧ Ruler.frame (board b a) (D+t)=Ruler.frame (board a b) t := by
  rw [Ruler.add,e.copy,Nat.add_mod,Nat.mod_eq_zero_of_dvd e.phase,Nat.zero_add,Nat.mod_mod]
  exact ⟨rfl,rfl⟩

theorem Twin.raw (r : Int) (t : Nat) :
    run (board b a) (D+t) (r+↑(D+t:Nat))=run (board a b) t (r+↑t) :=
  congrFun (e.same t).2 r

end Rule30.DoubleRelay.Bobbin.Track.Mirror
