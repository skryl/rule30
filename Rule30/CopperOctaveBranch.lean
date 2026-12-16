import Rule30.CopperOctaveStation

/-! The conditional write at the selected command matters. Suppressing that one high in a diagnostic source run gives the singleton orbit in 59 steps. The unmodified source has no triple. -/
namespace Rule30.Copper.Octave
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

/-- A diagnostic source modification only. -/
def omitted (c : CTS.Config p) : CTS.Config p := ⟨c.phase,false::c.tape.tail⟩

set_option maxHeartbeats 3500000 in
private theorem erasure :
    (CTS.next (omitted (target true 0))).tape=(target true 0).tape.tail ∧
    (iterateSource CTS.next (omitted (target true 0)) 59).phase=(Track.Latch.seed payload).phase ∧
    (iterateSource CTS.next (omitted (target true 0)) 59).tape=(Track.Latch.seed payload).tape :=
  by decide +kernel

theorem long : (p.rules ⟨5,by decide⟩).length=36 := by decide +kernel

variable {h : Nat} (z : Fill h)

theorem lost :
    let q := now z true (K h)
    (CTS.next (omitted q)).tape=q.tape.tail ∧
    iterateSource CTS.next (omitted q) 59=Track.Latch.seed payload := by
  have a : now z true (K h)=target true 0 := arrival z true 0
  dsimp only
  rw [a]
  refine ⟨erasure.1,?_⟩
  have ext (u v : CTS.Config p) (e : u.phase=v.phase) (t : u.tape=v.tape) : u=v := by
    cases u;cases v;simp_all
  exact ext _ _ erasure.2.1 erasure.2.2

theorem veto (j : Nat) :
    ¬Triple (root z true) j ∧
    (Triple (omitted (now z true (K h))) (59+j) ↔ j%40=0) := by
  refine ⟨quiet z j,?_⟩
  rw [Triple,High,High,High,Nat.add_assoc 59 j,Nat.add_assoc 59 j 20,
    plus,plus _ 59 (j+10),plus _ 59 (j+20),(lost z).2]
  exact Track.Latch.triple_iff payload _

theorem generated (b : Bool) : (tape z b).length<K h := by
  have := room h
  rw [full]
  omega

theorem programSize : p.size=8 := rfl

end Rule30.Copper.Octave
