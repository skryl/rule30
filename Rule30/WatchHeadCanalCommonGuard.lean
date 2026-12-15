import Rule30.WatchHeadCanalCommonSignal

/-! The actual receiver rejects thirty-eight successive physical
tests before the local contact, or re-arms forever. At separation
13m the stationary pair runs the same receiver with 129m more
rejections. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
open Probe Packet

private def ready (t z : Nat) := (t%13==4) && (z%8==3)

private theorem boot : ∀ a : Bool, inspect ready 4 0 (fuel (tape a))=true :=
  by decide +kernel

variable (n : Nat) (a : Bool)

theorem localArm : Armed (run (board n a) 4) (site n) := by
  obtain ⟨q,z,h,e⟩ := inspected (boot a) (site n)
  rw [ready,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  refine ⟨q.2,?_⟩
  intro i hi
  have l : z%2^3=3 := h.2
  rw [board,e,upper,←l,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

private theorem west {x : Row} {b : Int} {t : Nat}
    (h : Lower x b t) (i : Nat) : Lower x (b-41*↑i) (t+i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [show b-41*↑(i+1:Nat)=b-41*↑i-41 by omega,←Nat.add_assoc]
    exact ih.west

theorem arms {x : Row} (h : Armed x (site (13*n))) : Armed x 0 := by
  cases n with
  | zero => exact h
  | succ m =>
    let k := 13*(m+1)-1
    have q := west h.1 k
    rw [show site (13*(m+1))-41*↑k=41 by unfold site k;omega] at q
    have p : Lower x 41 3 := q.phase (by unfold k;omega)
    refine ⟨by simpa using p.west,?_⟩
    intro i hi
    have t : ∀ i : Fin 3, (3:Nat).testBit i.val=ground 3 (40-i.val) :=
      by decide +kernel
    rw [show (0:Int)+1+↑i=41-↑(40-i:Nat) by omega,p]
    exact t ⟨i,hi⟩

theorem requestTime :
    let x := run (board (13*n) true) 4
    let k := 38+129*n
    (∀ i<k, testAt x 0 i=false) ∧ testAt x 0 k=true := by
  intro x k
  apply (Probe.signal (k:=k) (arms n (localArm _ true))).mp
  have h := first (13*n) (13*n)
  rw [site,Int.sub_self,show 505+129*(13*n)=4+(13*k+7) by unfold k;omega] at h
  exact ⟨by rw [←run_add];exact h.1,fun i l => by rw [←run_add];exact h.2 _ (by omega)⟩

theorem noRequest : ∀ i, testAt (run (board (13*n) false) 4) 0 i=false := by
  apply (Probe.quiet (arms n (localArm _ false))).mp
  intro i
  have e := negative (13*n) (13*n) (4+i)
  rwa [site,Int.sub_self,run_add] at e

theorem repeated (m : Nat) (h : m≤38+129*n) :
    Armed (run (board (13*n) a) (4+13*m)) 0 := by
  rw [run_add]
  apply (Probe.ready (k:=m) (arms n (localArm _ _)) _).1
  intro i l
  cases a
  · exact noRequest n i
  exact (requestTime n).1 i (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
