import Rule30.DoubleTapeQuadGateArithmetic

/-!
A nonterminal alarm for an actual two-bank computation. An extra
arbitrary high byte makes the final state visible by the same
nondestructive operation as all intermediate states.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Arithmetic Two.Feedback
open Five.Triple (Kind)
set_option Elab.async false

def ask (s : State) : Schedule := fun _ => ⟨true,s⟩
def line (u : Job) (r : Schedule) := channel u.script r (u.n+1)
def word (u : Job) (r : Schedule) (s : State) := input 3 u.script r (u.n+1) s
def date (i : Nat) := 39140*i+3330

variable {u : Job} {r : Schedule} {s : State} {i j : Nat}

theorem open_line (u : Job) (r : Schedule) (s : State) :
    (line u r).Ready 0 (word u r s) s := ready _ _ _ _

theorem prepared (u : Job) : u.Prepared u.script (u.n+1) 0 :=
  ⟨by omega,u.first,by rw [Nat.zero_add];exact u.second⟩

theorem physical (u : Job) (r : Schedule) (s : State) :
    u.Trace (line u r) (word u r s) s :=
  (Job.execute (open_line u r s) (prepared u)).1

theorem first (u : Job) (s : State) (h : i≤u.x.n) :
    Stream.state u.script s i=u.x.state .initial s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := u.first i h
    rw [Nat.zero_add] at e
    rw [Stream.state,e,ih (by omega)]
    rfl

theorem second (u : Job) (s : State) (h : i≤u.y.n) :
    Stream.state u.script s (u.x.n+i)=u.y.state .relay (u.request s) i := by
  induction i with
  | zero =>
    rw [Nat.add_zero,Arithmetic.Bank.state,Stream.state,Job.request,Arithmetic.Bank.next]
    exact first (i:=u.x.n) u s (Nat.le_refl _)
  | succ i ih =>
    rw [←Nat.add_assoc,Stream.state,u.second i h,ih (by omega)]
    rfl

def live (u : Job) (s : State) (i : Nat) : State :=
  if i<u.x.n then u.x.state .initial s i
  else u.y.state .relay (u.request s) (i-u.x.n)

theorem at_boundary (u : Job) (s : State) (h : i≤u.n) :
    Stream.state u.script s i=live u s i := by
  rw [live]
  split
  · exact first u s (by omega)
  have e := second (i:=i-u.x.n) u s (by unfold Job.n at h;omega)
  rwa [Nat.add_sub_of_le (by omega)] at e

theorem recurrent (u : Job) (r : Schedule) (s : State) (t : Nat) :
    sensor.fires (run (word u r s) t) ↔
      ∃ i, i≤u.n ∧ t=date i ∧ (r i).enabled=true ∧ live u s i=(r i).target := by
  rw [word,Uniform.report u.period]
  apply exists_congr
  intro i
  by_cases e : i≤u.n
  · rw [at_boundary u s e,Nat.lt_succ_iff]
    rfl
  simp only [Nat.lt_succ_iff,e,false_and]

theorem prior (a : Arithmetic.Bank) (g : Kind) (q : State) (e : a.next g q=2)
    (pos : 0<i) (le : i≤a.n) : a.state g q i=2 := by
  have aux (j : Nat) (h : i≤j) (v : a.state g q j=2) : a.state g q i=2 := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases b : i=j+1
      · rwa [b]
      rw [a.step,Arithmetic.Bank.mode,if_neg (by omega),Arithmetic.Byte.high] at v
      split at v
      · exact ih (by omega) v
      contradiction
  exact aux a.n le e

theorem request (h : u.x.amount=2) : u.request 3=2 := by
  rw [Fin.ext_iff,Job.request,u.x.initial,h]
  rfl

theorem result (h : u.y.amount=1) : u.y.next .relay 2=2 := by
  rw [Fin.ext_iff,u.y.relay,h]
  rfl

theorem plateau (a : u.x.amount=2) (b : u.y.amount=1) (pos : 0<i) (le : i≤u.n) :
    live u 3 i=2 := by
  rw [live]
  split
  · exact prior _ _ _ (request a) pos (by omega)
  rw [request a]
  by_cases h : i=u.x.n
  · rw [h,Nat.sub_self];rfl
  exact prior _ _ _ (result b) (by omega) (by unfold Job.n at le;omega)

theorem pulses (a : u.x.amount=2) (b : u.y.amount=1) (t : Nat) :
    sensor.fires (run (word u (ask 2) 3) t) ↔
      ∃ i, 0<i ∧ i≤u.n ∧ t=date i := by
  rw [recurrent]
  constructor
  · rintro ⟨i,l,rfl,_,e⟩
    cases i with
    | zero =>
      have z : live u 3 0=3 := (at_boundary u 3 (by omega : 0≤u.n)).symm
      rw [z] at e
      contradiction
    | succ i => exact ⟨_,by omega,l,rfl⟩
  rintro ⟨i,h,l,rfl⟩
  exact ⟨i,l,rfl,rfl,plateau a b h l⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
