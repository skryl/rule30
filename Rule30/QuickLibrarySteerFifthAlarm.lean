import Rule30.QuickLibrarySteerFifthClock

namespace Rule30.Quick.Seven.Library.Steer.Fifth
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A visit reads site 2 directly. The first low produces
a pair of adjacent lows at site 0. No phase information is needed. -/

def quiet (x : Row) (n : Nat) := ∀k<n,run x (5*k) 2=true
def trip (x : Row) (n : Nat) := quiet x n ∧ run x (5*n) 2=false
def alarm (x : Row) (t : Nat) := run x t 0=false ∧ run x (t+1) 0=false

variable {x : Row} {n : Nat}

theorem Head.returns (h : Head x) (a : quiet x n) : Head (run x (5*n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (fun k l => a k (by omega))).next (a n (by omega))

theorem Head.beats (h : Head x) (a : quiet x n) (t : Nat) (l : t<5*n+4) :
    run x t 0=beat t := by
  have v := h.returns (n:=t/5) (fun k e => a k (by omega))
  by_cases r : t%5<4
  · have g := v.before (t%5) r
    rw [←run_add,Nat.div_add_mod,beat,Nat.mod_mod] at g
    exact g
  have p := v.four.trans (a _ (by omega))
  rw [←run_add,show 5*(t/5)+4=t by omega] at p
  rw [beat,show t%5=4 by omega];exact p

theorem noDouble : ∀k : Fin 5, ¬(beat k.val=false ∧ beat (k.val+1)=false) := by
  decide +kernel

theorem Head.beforeTrip (h : Head x) (a : quiet x n) (t : Nat) (l : t<5*n+3) :
    ¬alarm x t := by
  rw [alarm,h.beats a _ (by omega),h.beats a _ (by omega)]
  have p := noDouble ⟨t%5,by omega⟩
  simp only [beat,Nat.mod_mod,show (t%5+1)%5=(t+1)%5 by omega] at p
  exact p

theorem Head.first (h : Head x) (a : trip x n) :
    alarm x (5*n+3) ∧ ∀t<5*n+3,¬alarm x t := by
  refine ⟨?_,h.beforeTrip a.1⟩
  have v := h.returns a.1
  rw [alarm,show 5*n+3+1=5*n+4 by omega,run_add,run_add]
  exact ⟨v.before 3 (by decide),v.four.trans a.2⟩

theorem Head.exact (h : Head x) :
    (∃t,alarm x t) ↔ ∃n,run x (5*n) 2=false := by
  constructor
  · rintro ⟨t,b⟩
    apply Classical.byContradiction
    intro f
    have a : quiet x (t+1) := by
      intro k _
      cases q : run x (5*k) 2
      · exact False.elim (f ⟨k,q⟩)
      rfl
    exact h.beforeTrip a t (by omega) b
  rintro ⟨n,q⟩
  apply Classical.byContradiction
  intro f
  have a (m : Nat) : quiet x m := by
    induction m with
    | zero => exact fun k l => by omega
    | succ m ih =>
      intro k l
      by_cases e : k=m
      · subst k
        cases b : run x (5*m) 2
        · exact False.elim (f ⟨_,(h.first (n:=m) ⟨ih,b⟩).1⟩)
        rfl
      exact ih k (by omega)
  exact f ⟨_,(h.first (n:=n) ⟨a n,q⟩).1⟩

theorem trip.prev (q : x 2=true) (a : trip (run x 5) n) : trip x (n+1) := by
  constructor
  · intro k l
    cases k with
    | zero => exact q
    | succ k =>
      rw [show 5*(k+1)=5+5*k by omega,run_add]
      exact a.1 k (by omega)
  rw [show 5*(n+1)=5+5*n by omega,run_add]
  exact a.2

end Rule30.Quick.Seven.Library.Steer.Fifth
