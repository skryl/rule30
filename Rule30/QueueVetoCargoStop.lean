import Rule30.QueueVetoCargoClock

/-! The monitor waits long enough for actual exhaustion.
No replacement stopping predicate is needed. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

variable (w : Word) (b : Bool)

def last (n : Nat) := count n+4*n

theorem endRank (n : Nat) : rank n=last n+4 := by
  unfold rank size last
  omega

theorem arrives : current w b (last w.length)=first (token b) := by
  rw [last,current,state,plus]
  change iterateSource CTS.next (current w b (count w.length)) _=_
  rw [reached,clear]

theorem drain : current w false (rank w.length)=first [] := by
  rw [endRank,current,state,plus]
  change iterateSource CTS.next (current w false (last w.length)) _=_
  rw [arrives]
  simp [iterateSource,first,CTS.initial,CTS.next,program,token] <;> decide

theorem regenerate (j : Nat) :
    current w true (last w.length+4*j)=first (token true) := by
  induction j with
  | zero => exact arrives w true
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current w true (last w.length+4*j)) _=_
    rw [ih]
    simp [iterateSource,first,CTS.initial,CTS.next,program,token] <;> decide

private theorem permanent {s : CTS.Config program} {i j : Nat} (l : i≤j)
    (h : CTS.halted (iterateSource CTS.next s i)) :
    CTS.halted (iterateSource CTS.next s j) := by
  rw [show j=i+(j-i) by omega,plus]
  generalize e : iterateSource CTS.next s i=v at *
  have u : CTS.next v=v := by
    cases v with
    | mk p w =>
      change w=[] at h
      rw [h]
      rfl
  induction (j-i) with
  | zero => exact h
  | succ t ih => rw [iterateSource,u];exact ih

theorem alive : live program (input w b) (rank w.length) := by
  intro i l h
  rw [endRank] at l
  have z : CTS.halted (current w b (last w.length+3)) := permanent (by omega) h
  rw [current,state,plus] at z
  change CTS.halted (iterateSource CTS.next (current w b (last w.length)) 3) at z
  rw [arrives] at z
  exact List.cons_ne_nil b [] z

theorem productive (i : Nat) : ¬CTS.halted (current w true i) := by
  intro h
  have z : CTS.halted (current w true (last w.length+4*i)) := permanent (by omega) h
  rw [regenerate] at z
  exact List.cons_ne_nil _ _ z

theorem halting : Halts CTS.next CTS.halted (first (input w b)) ↔ b=false := by
  cases b
  · have z : CTS.halted (current w false (rank w.length)) := by rw [drain];rfl
    exact iff_of_true ⟨_,z⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => productive w i h) (by decide)

theorem early : physical w false (rank w.length)≤5*date w.length := by
  have t : time w false (rank w.length)≤5*bill w false := by
    have a : 2^rank w.length≤bill w false := (range ..).1
    change age _ (current w false (rank w.length)).tape-age 0 (input w false)≤_
    rw [drain,show (first []).tape=[] from rfl,age,show body []=0 from rfl]
    omega
  rw [physical,←common w false,Nat.mul_left_comm 5]
  exact Nat.mul_le_mul_left _ t

theorem move (i : Nat) (h : live program (input w b) (i+1)) :
    let c := sender w b
    let u := time w b i
    let s := current w b i
    State c s u ∧ parse c 6 (c.row u) i s.tape=true ∧
    ∃ j,0<j ∧ (∀ d,Move c [1,1,0,4] (c.row u) d ↔ d=j) ∧
      u+j=time w b (i+1) ∧ State c (CTS.next s) (u+j) :=
  Queue.Binary.move (loaded w b) rfl h

theorem generatedRead :
    let k := count w.length
    let c := sender w b
    let u := time w b k
    State c (first (payload w b)) u ∧
    parse c 6 (c.row u) k (payload w b)=true ∧
    ∃ j,0<j ∧ (∀ d,Move c [1,1,0,4] (c.row u) d ↔ d=j) ∧
      u+j=time w b (k+1) ∧ State c (CTS.next (first (payload w b))) (u+j) := by
  have q := move w b (count w.length) (fun i l => alive w b i (by unfold rank size;omega))
  dsimp only at q
  rw [reached] at q
  exact q

end Rule30.QueueVeto.Cargo
