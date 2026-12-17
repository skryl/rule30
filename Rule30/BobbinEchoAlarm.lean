import Rule30.BobbinEchoImpact

/-! An entire family of later rays can still trip the same detector after the rank-four appointment. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def openPhase (d : Nat) := d%13=0 ∨ d%13=3 ∨ d%13=8

theorem packet :
    ∀ p : Fin 13,p.val=4 ∨ p.val=7 ∨ p.val=12 →
      Queue.Tower.Sentry.Canal.clock p.val=true ∧
      ∀ z∈Queue.Tower.Sentry.Canal.safe p.val,z.testBit 0=true ∧ z.testBit 1=true := by decide +kernel

theorem chime (n : Nat) (g : openPhase d) :
    actual n (due n+d) 0=true ∧ actual n (due n+d) 1=true ∧ actual n (due n+d) 2=true := by
  obtain ⟨u,z,v,h⟩ := Reach.locked (Crossing.silent (n:=n)) d
  have p := packet ⟨(4+d)%13,by omega⟩ (by unfold openPhase at g;dsimp;omega)
  have c := u.current
  have f := h 0 (by decide)
  have m := h 1 (by decide)
  have e := p.2 _ v
  rw [←run_add,show Queue.Tower.Sentry.Canal.clock (4+d)=
      Queue.Tower.Sentry.Canal.clock ((4+d)%13) by simp [Queue.Tower.Sentry.Canal.clock],p.1] at c
  rw [←run_add,e.1,Int.natCast_zero,Int.add_zero] at f
  rw [←run_add,e.2,Int.natCast_one,show Crossing.base n+1+1=Crossing.base n+2 by omega] at m
  rw [actual,start,Crossing.row,Copper.translate,Copper.translate,Copper.translate,Int.add_zero]
  exact ⟨c,f.symm,m.symm⟩

theorem ray (n d : Nat) (l : s≤t) :
    Rightmost (trial n d s t) (actual n t) (site n t d) := by
  have h : Rightmost (CyclicScan.Duet.change (actual n s) (site n s d) true)
      (actual n s) (site n s d) := by
    constructor
    · rw [CyclicScan.Duet.change.bit,Bool.xor_true];simp
    exact fun _ e => CyclicScan.Duet.change.other _ _ _ (by omega)
  have f := h.after (t-s)
  unfold actual at f
  rw [←run_add,Nat.add_sub_of_le l,show site n s d+↑(t-s)=site n t d by
    rw [coordinates,coordinates];omega] at f
  rw [trial,QueueVeto.Frontier.Trace.edit,if_neg (by omega)]
  exact f

theorem first (n : Nat) (g : openPhase d) (l : s≤due n+d) :
    reports (trial n d s) (due n+d) := by
  have h := ray n d l
  rw [show site n (due n+d) d=0 by rw [coordinates];omega] at h
  obtain ⟨u,v,w⟩ := chime n g
  constructor
  · rw [Crossing.fires,Bool.eq_not_of_ne h.1,u,h.2 1 (by decide),h.2 2 (by decide),v,w]
    decide
  intro t e
  by_cases q : t<s
  · rw [trial,QueueVeto.Frontier.Trace.edit,if_pos q]
    exact Crossing.quiet _ _
  have b := (ray n d (Nat.le_of_not_gt q)).2
  rw [Crossing.fires,b 0 (by rw [coordinates];omega),b 1 (by rw [coordinates];omega),
    b 2 (by rw [coordinates];omega),←Crossing.fires]
  exact Crossing.quiet _ _

theorem atMilestone (n : Nat) (k : Fin 6) :
    reports (altered n k) (due (delay n)+lag k) := by
  have p := (symbols k).2.2.2
  apply first
  · unfold openPhase
    decide +revert +kernel
  rw [limit]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
