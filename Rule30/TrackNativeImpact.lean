import Rule30.TrackNativeCorridor

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

variable {x : Row} {p q : Int} {t : Nat} {b : Bool}

structure Impact (x : Row) (p q : Int) (t : Nat) (b : Bool) : Prop where
  time : 0<t
  approach : ∀m,m<t → run x m (p+↑m)= !b ∧ run x m (q-↑m)=true
  gate : (run x (t-1) (p+↑t) || run x (t-1) (p+↑t+1))=true
  result : run x t (p+↑t)=b

/-- A high moving west and the complemented bit moving east arrive
on adjacent sites or with one blank between them. Both geometries
give the same decoded bit on the following generation. -/
theorem hit (l : 0<t) (g : q=p+2*t ∨ q+1=p+2*t)
    (c : Corridor x p q b) : Impact x p q t b := by
  have r (m : Nat) (h : m<t) : run x m (p+↑m)= !b ∧ run x m (q-↑m)=true := by
    rw [TrackRay.east (fun i v a => c.gap i v (by omega)),c.west,
      TrackRay.west (fun i a v => c.gap i (by omega) v),c.east]
    exact ⟨rfl,rfl⟩
  obtain ⟨y,z⟩ := r (t-1) (by omega)
  have w : (run x (t-1) (p+↑t) || run x (t-1) (p+↑t+1))=true := by
    rcases g with f|f
    · rw [show p+↑t+1=q-↑(t-1:Nat) by omega,z,Bool.or_true]
    rw [show p+↑t=q-↑(t-1:Nat) by omega,z,Bool.true_or]
  refine ⟨l,r,w,?_⟩
  have a : run x t=step (run x (t-1)) := by
    have z := show t-1+1=t by omega
    exact (congrArg (run x) z.symm).trans (run.eq_2 ..)
  rw [a,step,localRule,w,show p+↑t-1=p+↑(t-1:Nat) by omega,y,
    Bool.xor_true,Bool.not_not]

/-- No values outside the corridor participate in this reception. -/
theorem edit {y : Row} {v : Bool} (l : 0<t) (g : q=p+2*t ∨ q+1=p+2*t)
    (c : Corridor x p q b) (e : y p= !v)
    (h : ∀i,p<i → i≤q → y i=x i) : Impact y p q t v :=
  hit l g ⟨e,(h q (by omega) (Int.le_refl _)).trans c.east,
    fun i a z => (h i a (by omega)).trans (c.gap i a z)⟩

end Rule30.TrackNative
