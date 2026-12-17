import Rule30.TrackRibbonSource

/-! Two source behaviors with opposite length parity. A power of
two reduces to a singleton and drains. A length 4k+3 with ones at
every index 4i+2 reaches a nonempty fixed sweep of all ones. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound
open RelayGate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def Drain (v : Word) := ∃d : Nat,v.length=2^(d+1)
def Cycle (v : Word) := ∃k : Nat,v.length=4*k+3 ∧ ∀i,i≤k → v[4*i+2]?=some true
def stopped (p : Bool) (v : Word) := Weave.Stops (Track.machine program).compile (p,v)

theorem drains {v : Word} (h : Drain v) : stopped false v ∧ odd v=false := by
  obtain ⟨d,l⟩ := h
  obtain ⟨u,q,e,_⟩ := Track.down program v (d+1) 1 (by rw [l,Nat.mul_one])
  constructor
  · unfold stopped
    rw [Track.shifted _ _ (d+1),q,Weave.Machine.terminal]
    cases u with
    | nil => contradiction
    | cons a u =>
      have a : u=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at e;omega)
      subst u
      exact ⟨2,rfl⟩
  rw [odd,l,Nat.pow_succ]
  exact decide_eq_false (by omega)

theorem double (n : Nat) : (List.replicate n true).flatMap (Track.emit program)=
    List.replicate (2*n) true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih,Nat.mul_succ];rfl

private theorem renew (k : Nat) (v : Word) (l : v.length=2*(k+1))
    (e : ∀i,i≤k → v[2*i+1]?=some true) :
    (Track.machine program).turn (true,v)=(true,List.replicate (2*(k+1)) true) := by
  have s : Track.thin v.tail=List.replicate (k+1) true := by
    apply List.ext_getElem?
    intro i
    by_cases d : i≤k
    · rw [Track.thin_tail,e i d,List.getElem?_eq_getElem (by simp;omega),
        List.getElem_replicate]
    rw [List.getElem?_eq_none (by rw [Track.thin_length,List.length_tail];omega),
      List.getElem?_eq_none (by rw [List.length_replicate];omega)]
  rw [Track.substitute,s,l,double,decide_eq_true (by omega)]

theorem fixed (k : Nat) :
    let z : Weave.State := (true,List.replicate (2*(k+1)) true)
    (Track.machine program).turn z=z := by
  apply renew k _ (List.length_replicate ..)
  intro i l
  rw [List.getElem?_eq_getElem (by rw [List.length_replicate];omega),List.getElem_replicate]

theorem reached {v : Word} {k : Nat} (l : v.length=4*k+3)
    (e : ∀i,i≤k → v[4*i+2]?=some true) :
    (Track.machine program).state (false,v) 2=(true,List.replicate (2*(k+1)) true) := by
  rw [Weave.Machine.state,Weave.Machine.state,Weave.Machine.state,Track.halve,
    decide_eq_true (by omega)]
  apply renew k _ (by rw [Track.thin_length];omega)
  intro i a
  rw [Track.thin_at,show 2*(2*i+1)=4*i+2 by omega,e _ a]

theorem loops {v : Word} (h : Cycle v) : ¬stopped false v ∧ odd v=true := by
  obtain ⟨k,l,e⟩ := h
  refine ⟨?_,decide_eq_true (by omega)⟩
  let z : Weave.State := (true,List.replicate (2*(k+1)) true)
  have f (n : Nat) : (Track.machine program).state z n=z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Weave.Machine.state,ih];exact fixed k
  unfold stopped
  rw [Track.shifted _ _ 2,reached l e,Weave.Machine.terminal]
  rintro ⟨n,r⟩
  rw [f n] at r
  have q := congrArg List.length r
  change (List.replicate (2*(k+1)) true).length=0 at q
  rw [List.length_replicate] at q
  omega

theorem criterion (gs : List Group) (b : Bool) (h : Drain (burst gs) ∨ Cycle (burst gs)) :
    Halts CTS.next CTS.halted (source (input gs b)) ↔ odd (burst gs)=false := by
  change Weave.Stops (Track.machine program).compile (false,input gs b) ↔ _
  rw [Track.shifted _ _ 2,substitute]
  rcases h with d|c
  · exact iff_of_true (drains d).1 (drains d).2
  exact iff_of_false (loops c).1 (by rw [(loops c).2];decide)

theorem signal (gs : List Group) (b : Bool) :
    alarmBit.eventually (install (input gs b)) ↔ odd (burst gs)=false := by
  rw [(Shell.verdict (report_phase gs b)).1,Bool.not_eq_true']

theorem detects (gs : List Group) (b : Bool) (h : Drain (burst gs) ∨ Cycle (burst gs)) :
    alarmBit.eventually (install (input gs b)) ↔ Halts CTS.next CTS.halted (source (input gs b)) :=
  (signal gs b).trans (criterion gs b h).symm

end Rule30.TrackRibbon
