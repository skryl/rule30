import Rule30.QuickLibrarySteerPicketClock

namespace Rule30.Quick.Seven.Library.Steer.Picket
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! The first low at a visit gives the very first 101 mark at site zero. -/

def quiet (x : Row) (n : Nat) := ∀k<n,run x (4*k) 2=true
def trip (x : Row) (n : Nat) := quiet x n ∧ run x (4*n) 2=false
def alarm (x : Row) (t : Nat) := run x t 0=true ∧ run x (t+1) 0=false ∧ run x (t+2) 0=true

variable {x : Row} {n : Nat}

theorem Head.returns (h : Head x) (a : quiet x n) : Head (run x (4*n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (fun k l => a k (by omega))).next (a n (by omega))

theorem Head.beats (h : Head x) (a : quiet x n) (t : Nat) (l : t<4*n+2) :
    run x t 0=beat t := by
  have v := h.returns (n:=t/4) (fun k e => a k (by omega))
  have e : run (run x (4*(t/4))) (t%4) 0=beat (t%4) := by
    by_cases r : t%4<2
    · exact v.before _ r
    exact v.frame (a _ (by omega)) _ (by omega)
  rw [←run_add,Nat.div_add_mod,beat,Nat.mod_mod] at e
  exact e

theorem clean : ∀k : Fin 4, ¬(beat k.val=true ∧ beat (k.val+2)=true) := by decide +kernel

theorem Head.beforeTrip (h : Head x) (a : quiet x n) (t : Nat) (l : t<4*n) :
    ¬alarm x t := by
  intro g
  have e := g.1
  have q := g.2.2
  rw [h.beats a _ (by omega),beat] at e q
  have p := clean ⟨t%4,by omega⟩
  simp only [beat,Nat.mod_mod,show (t%4+2)%4=(t+2)%4 by omega] at p
  exact p ⟨e,q⟩

theorem Head.first (h : Head x) (a : trip x n) :
    alarm x (4*n) ∧ ∀t<4*n,¬alarm x t := by
  refine ⟨?_,h.beforeTrip a.1⟩
  have v := h.returns a.1
  rw [alarm,run_add,run_add,v.two,a.2]
  exact ⟨v 0 (by decide),v.before 1 (by decide),rfl⟩

theorem trip.prev (q : x 2=true) (a : trip (run x 4) n) : trip x (n+1) := by
  constructor
  · intro k l
    cases k with
    | zero => exact q
    | succ k =>
      rw [show 4*(k+1)=4+4*k by omega,run_add]
      exact a.1 k (by omega)
  rw [show 4*(n+1)=4+4*n by omega,run_add]
  exact a.2

end Rule30.Quick.Seven.Library.Steer.Picket
