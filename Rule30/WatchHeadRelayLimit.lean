import Rule30.WatchHeadRelayReader

/-!
Why the observer cannot simply be removed. The same orbit
contains arbitrarily late restarts of any requested source
configuration, each with a consistent infinite continuation.
An uncontrolled search for the alarm would always succeed.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open CTS (Config)

theorem laterPhase (p : Target) (q : p.Phase) (t : Nat) : ∃ i,t<i ∧ q=phase p i := by
  refine ⟨q.val+p.prog.size*(t+1),?_,?_⟩
  · have := Nat.le_mul_of_pos_left (t+1) p.prog.positive
    omega
  apply Fin.ext
  simp [phase,Nat.mod_eq_of_lt q.isLt]

theorem laterAge (p : Target) (u : Word) (j : Nat) (w : Word) :
    j<age p u j (HeadRom.launch j w) := by
  have h : 5*j<HeadRom.scale j := Nat.lt_two_pow_self
  have a : HeadRom.scale j≤HeadRom.launch j w :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have b := Nat.le_mul_of_pos_left (HeadRom.launch j w)
    (by rw [two];exact Nat.two_pow_pos _ : 0<cadence p u)
  unfold age
  omega

theorem restart (p : Target) (u : Word) (v : Config p.prog) (T : Nat) :
    ∃ t y,T<t ∧ Linked p v y ∧
      State p u y (frame ((encoding p).row u) t) (bound p u+2*t) := by
  obtain ⟨i,l,e⟩ := laterPhase p v.phase (T+initialTime p u)
  let y := enter p i v.tape
  let n := age p u y.1 (HeadRom.launch y.1 y.2)
  have a : i≤y.1 := Nat.le_mul_of_pos_left _ (positive p)
  have b : y.1<n := laterAge _ _ _ _
  let t := n-initialTime p u
  refine ⟨t,y,by unfold t;omega,⟨i,e,rfl⟩,?_,Span.widened (covered p u) t⟩
  rw [installed,starts,←Ruler.add,Nat.add_sub_of_le (by omega : initialTime p u≤n)]
  rfl

theorem continuation (p : Target) (u : Word) (v : Config p.prog) (T : Nat) :
    ∃ t,T<t ∧ ∀ n,∃ y B,Linked p (iterateSource CTS.next v n) y ∧
      State p u y (sample (length p) (frame ((encoding p).row u) t)
        (bound p u+2*t) (size p*n)) B := by
  obtain ⟨t,y,a,g,e⟩ := restart p u v T
  exact ⟨t,a,fun n => ⟨_,_,follows g n,loop e _⟩⟩

theorem spurious (p : Target) (u : Word) (T : Nat) :
    ∃ t,T<t ∧ alarm (length p) (frame ((encoding p).row u) t)=true := by
  obtain ⟨t,y,a,g,e⟩ := restart p u ⟨p.mark,[true]⟩ T
  exact ⟨t,a,(flags e).1.mpr ((controls g (positive p)).1.mpr ⟨rfl,rfl,rfl⟩)⟩

theorem dark (p : Target) (n : Nat) :
    alarm (length p) (sample (length p) ((encoding p).row []) (bound p []) n)=false := by
  have g := (flags (loop (init p []) n)).1
  rw [enter,zero,quiet] at g
  simp [Hit] at g
  exact g

end Rule30.HeadRelay
