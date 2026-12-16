import Rule30.QueueVetoWireProgram
import Rule30.QueueVetoRewriteBase

/-! A genuine generated family for the tap test. Exactly
one nonempty write per original pair. The two-symbol table
is fixed for every length and every data word. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)

def program : CTS.Program := ⟨2,by decide,fun i => [decide (i.val=1)]⟩

def pairs : Word → Word
  | [] => []
  | b::w => (!b)::b::pairs w

def first (w : Word) := CTS.initial program w
def current (w : Word) := state program (pairs w)

theorem pairsLength (w : Word) : (pairs w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [pairs,List.length_cons,List.length_cons,ih,List.length_cons,Nat.mul_succ]

theorem onePair (b : Bool) (w : Word) :
    iterateSource CTS.next (first ((!b)::b::w)) 2=first (w++[b]) := by
  cases b <;> simp [iterateSource,first,CTS.next,CTS.initial,program]

theorem pass (v w : Word) :
    iterateSource CTS.next (first (pairs v++w)) (2*v.length)=first (w++v) := by
  induction v generalizing w with
  | nil => simp [pairs,iterateSource]
  | cons b v ih =>
    rw [pairs,List.cons_append,List.cons_append,List.length_cons,Nat.mul_succ,
      Nat.add_comm,plus,onePair,List.append_assoc,ih,List.append_assoc];rfl

theorem sweep (p u : Word) :
    current (p++u) (2*p.length)=first (pairs u++p) := by
  have q : pairs (p++u)=pairs p++pairs u := by
    induction p with
    | nil => rfl
    | cons b p ih => rw [List.cons_append,pairs,ih,pairs,List.cons_append,List.cons_append]
  rw [current,q,state]
  exact pass p _

theorem generated (w : Word) : current w (2*w.length)=first w := by
  simpa [pairs] using sweep w []

theorem writes (p u : Word) (b : Bool) :
    let v := p++b::u
    let i := 2*p.length
    let z := pairs u++p
    current v i=first ((!b)::b::z) ∧
    (current v (i+1)).tape=b::(z++if b then [] else [false]) ∧
    current v (i+2)=first (z++[b]) := by
  dsimp only
  refine ⟨sweep p _,?_,?_⟩
  · rw [current,successor]
    change (CTS.next (current _ _)).tape=_
    rw [sweep]
    cases b <;> simp [pairs,first,CTS.initial,CTS.next,program]
  rw [current,state,plus]
  change iterateSource CTS.next (current (p++b::u) (2*p.length)) 2=_
  rw [sweep]
  exact onePair _ _

theorem alive (w : Word) : live program (pairs w) (2*w.length) := by
  intro i g h
  have a := List.take_append_drop (i/2) w
  obtain ⟨b,u,m⟩ : ∃ b u,w.drop (i/2)=b::u := by
    cases d : w.drop (i/2) with
    | nil =>
      have z := congrArg List.length d
      rw [List.length_drop,List.length_nil] at z
      omega
    | cons b u => exact ⟨b,u,rfl⟩
  rw [m] at a
  have t := writes (w.take (i/2)) u b
  dsimp only at t
  rw [a,List.length_take,Nat.min_eq_left (by omega)] at t
  change (current w i).tape=[] at h
  rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with e|e
  · rw [e,t.1] at h
    exact List.cons_ne_nil _ _ h
  rw [e,t.2.1] at h
  contradiction

end Rule30.QueueVeto.Wire
