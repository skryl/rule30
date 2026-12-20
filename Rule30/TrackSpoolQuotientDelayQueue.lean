import Rule30.TrackSpoolQuotientDelayTaps
import Rule30.TrackSpoolQuotientDelaySelectQueue
import Rule30.TrackSpoolQuotientDelayOrderDecode

/-!
Read a full one-sweep cyclic tag result from a single moving snapshot.
One ray breaks a known 34-tick rhythm, identifying the snapshot. The
finite set of sample offsets and the decoder depend only on the program,
phase and initial tape length. No delay measurement or input bits are
arguments of the decoder. This is still an external observer.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Order
open HiddenFollow.Phase
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def capacity (p : CTS.Program) (i : Fin p.size) : Nat → Nat
  | 0 => 0
  | n+1 => (packet (p.rules i)).length+capacity p (Tag.next (p:=p) i) n

def baseTime (p : CTS.Program) (i : Fin p.size) (n : Nat) :=
  age (data p i (List.replicate n false))

def event (x : Row) (t : Nat) := run x t (↑t) ≠ (Time.input t).1

theorem costEq {u v : Code} (h : u.map Prod.fst=v.map Prod.fst) :
    bound u=bound v ∧ u.length=v.length := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [bound]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      obtain ⟨k,b⟩ := a
      obtain ⟨l,d⟩ := c
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨e,f⟩ := ih h.2
      rw [bound,bound,e,h.1,List.length_cons,List.length_cons,f]
      exact ⟨rfl,rfl⟩

theorem common {u v : Code} (h : u.map Prod.fst=v.map Prod.fst) :
    age u=age v ∧ width (pack u)=width (pack v) := by
  obtain ⟨c,l⟩ := costEq h
  obtain ⟨a,b,d⟩ := dimensions u
  obtain ⟨e,f,g⟩ := dimensions v
  rw [b,d,f,g,padding,padding,a,e,c,l]
  exact ⟨rfl,rfl⟩

variable {p : CTS.Program} (i : Fin p.size) (w : Word)

theorem extent : (expanded p i w).length=capacity p i w.length := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [expanded,List.length_append,(reserved _ _).2,ih,List.length_cons,capacity]

theorem sufficient : pending p i w<2^capacity p i w.length := by
  rw [contents,←extent]
  exact fits _

theorem costKnown : age (data p i w)=baseTime p i w.length := by
  unfold baseTime
  apply (common _).1
  rw [data,data,(independent _ _ _).1,(independent _ _ _).1,List.length_replicate]

theorem pulse : Bridge.Arrival (board p i w) 0 24 .low (clock p i w) :=
  arrives (field (data p i w)) 0 p i w

theorem earliest : event (board p i w) (clock p i w) ∧
    ∀r<clock p i w,¬event (board p i w) r := by
  obtain ⟨before,now,sync⟩ := pulse i w
  constructor
  · have f := now 0 (by decide)
    simp only [frame,Int.natCast_zero,Int.add_zero,Int.zero_add] at f
    change (24+clock p i w)%34=18 at sync
    rw [event,Time.input,f,pair,sync]
    decide
  intro r l e
  have h := (Time.inputs (before r l)).1
  rw [frame,Int.zero_add] at h
  exact e h.symm

end Rule30.TrackSpool.Quotient.Delay.Order
