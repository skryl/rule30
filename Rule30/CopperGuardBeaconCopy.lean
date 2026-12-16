import Rule30.CopperGuardBeaconReader

/-!
A physical row at a sufficiently high, phase-aligned rank can
start another valid command sequence with any initial tape for
the same header. Only the original chain is authenticated.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Queue.Fast (Clock shape)
open Queue.Binary (capacity age cost emit Loaded)
open Queue.Flare.Focus.Path (live state successor)
open Pulse (Word)

private theorem member {a : Word} {s : List Word} (h : a∈s) :
    a.length≤s.flatten.length := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp h with e|e
    · rw [e];omega
    have := ih e
    omega

theorem width (p : Program) : 2≤(Queue.Fast.raw (GuardFork.program p)).length := by
  apply member (a:=[true,true])
  exact List.mem_ofFn.mpr ⟨⟨0,(GuardFork.program p).positive⟩,rfl⟩

variable (c : Clock) (p : Program) (w : Word)

def fits (r : Nat) := p.size ∣ r ∧ w.length≤capacity c (Queue.Fast.raw p).length r

def copy (r j : Nat) := due c (r+j) (state p w j).tape

theorem ample (a : 2≤(Queue.Fast.raw p).length) (limit : Nat) :
    ∃ r,limit<r ∧ fits c p w r := by
  let x := w.length+limit+1
  have d : x≤p.size*x := Nat.le_mul_of_pos_left _ p.positive
  have l := Nat.le_mul_of_pos_right (p.size*x) (by omega : 0<(Queue.Fast.raw p).length-1)
  exact ⟨p.size*x,by unfold x at *;omega,Nat.dvd_mul_right ..,
    by unfold capacity;unfold x at *;omega⟩

theorem future (r j : Nat) : r<copy c p w r j := by
  have g : r+j<2^(r+j) := Nat.lt_two_pow_self
  unfold copy due
  rw [GuardSentinel.anchorGap]
  omega

variable {r j : Nat}

theorem copyPhase (f : fits c p w r) (h : live p w j) :
    (state p w j).phase=Queue.phase p (3*(r+j)) := by
  let a := {c with E:=age 0 w}
  rw [(Queue.Binary.reaches (c:=a) rfl h).1]
  apply Fin.ext
  obtain ⟨m,e⟩ := f.1
  simp [Queue.phase,e,Nat.add_comm (p.size*m) j]

theorem copyUpdate (f : fits c p w r) (h : live p w j) {b : Bool} {v : Word}
    (e : (state p w j).tape=b::v) :
    (state p w (j+1)).tape=v++emit p (r+j) b := by
  rw [successor]
  cases b <;> simp [CTS.next,e,emit,Queue.production,copyPhase c p w f h]

theorem copyRoom (f : fits c p w r) (h : live p w j) :
    (state p w j).tape.length≤capacity c (Queue.Fast.raw p).length (r+j) := by
  induction j with
  | zero => exact f.2
  | succ j ih =>
    have l : live p w j := fun i a => h i (by omega)
    have a := ih l
    have n : (state p w j).tape≠[] := h _ (Nat.lt_succ_self _)
    cases e : (state p w j).tape with
    | nil => contradiction
    | cons b v =>
      rw [e] at a
      rw [copyUpdate c p w f l e]
      exact Queue.Binary.step _ _ _ _ a

theorem copyMove (g : Loaded c p) (f : fits c p w r) (h : live p w (j+1)) :
    ∃ d,0<d ∧ (∀ t, Move c (shape p) (c.row (copy c p w r j)) t ↔ t=d) ∧
      copy c p w r j+d=copy c p w r (j+1) := by
  have l : live p w j := fun i a => h i (by omega)
  have a := copyRoom c p w f l
  have n : (state p w j).tape≠[] := h _ (Nat.lt_succ_self _)
  cases e : (state p w j).tape with
  | nil => contradiction
  | cons b v =>
    rw [e] at a
    rw [copy,copy,copyUpdate c p w f l e,e]
    exact ⟨_,Nat.add_pos_left (Queue.Binary.crossed p (r+j) b v).1 _,
      chosen c g a,cross c p _ b v⟩

end Rule30.Copper.GuardBeacon
