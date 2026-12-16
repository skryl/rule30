import Rule30.ForwardLoomBobbinStripeAlarm

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! On the positive class only phase three may be high. On the
negative class phase three stays low and all four others are free. -/
def Only (w : Word) := ∀i,input w i=true → i%5=3
def Avoid (w : Word) := ∀i,input w i=true → i%5≠3
def Domain (w : Word) := Only w ∨ (w.length%5=4 ∧ Avoid w)

open Fifo (scan Tape Digit)

theorem occurrences (w : Word) (t : Nat) (r : Digit) :
    r∈(scan (Fifo.phase t) w).ones ↔ ∃i,input w i=true ∧ r=Fifo.phase (t+i) := by
  induction w generalizing t with
  | nil => simp [scan,input]
  | cons b w ih =>
    rw [scan,Fifo.pre,List.mem_append,←Fifo.phase.add,ih]
    constructor
    · rintro (q|⟨i,z,e⟩)
      · cases b
        · simp at q
        rw [if_pos rfl,List.mem_singleton] at q
        exact ⟨0,rfl,q⟩
      exact ⟨i+1,z,by rw [e,show t+1+i=t+(i+1) by omega]⟩
    rintro ⟨_|i,z,e⟩
    · left
      change b=true at z
      rw [z,if_pos rfl,List.mem_singleton]
      exact e
    exact .inr ⟨i,z,by rw [e,show t+(i+1)=t+1+i by omega]⟩

theorem scanBits (w : Word) (r : Digit) :
    r∈(scan 0 w).ones ↔ ∃i,input w i=true ∧ r.val=i%5 := by
  rw [show (0:Digit)=Fifo.phase 0 from rfl,occurrences]
  apply exists_congr
  intro i
  simp only [Nat.zero_add]
  exact and_congr Iff.rfl ⟨fun h => by rw [h];rfl,fun h => Fin.ext h⟩

theorem clear (q : Digit) (xs : Tape) (a : ∀r∈xs,r=3) : (Fifo.send q xs).ones=[] := by
  induction xs generalizing q with
  | nil => rfl
  | cons r xs ih =>
    rw [Fifo.send.cons,a r List.mem_cons_self]
    exact ih _ (fun d h => a d (List.mem_cons_of_mem r h))

variable {w : Word}

theorem Only.drains (a : Only w) : Port.drains w := by
  rw [Port.drains,Fifo.halt]
  refine ⟨1,clear _ _ ?_⟩
  intro r b
  obtain ⟨i,t,e⟩ := (scanBits _ _).mp b
  exact Fin.ext (e.trans (a _ t))

theorem Avoid.live (a : Avoid w) (l : w.length%5=4)
    (h : ∃i,input w i=true) : ¬Port.drains w := by
  have q : (scan 0 w).write=4 := by
    rw [show (0:Digit)=Fifo.phase 0 from rfl,Fifo.scan.write,Nat.zero_add]
    exact Fin.ext l
  have f : Fifo.Depth.Open (scan 0 w).ones := by
    constructor
    · obtain ⟨i,v⟩ := h
      have s := (scanBits w (Fifo.phase i)).mpr ⟨i,v,rfl⟩
      exact List.ne_nil_of_mem s
    intro r b
    obtain ⟨i,z,e⟩ := (scanBits _ _).mp b
    exact fun g => a i z (e.symm.trans (congrArg Fin.val g))
  rw [Port.drains,Fifo.halt]
  rintro ⟨n,m⟩
  have e : scan 0 w=⟨4,(scan 0 w).ones⟩ :=
    congrArg (fun s => Fifo.State.mk s (scan 0 w).ones) q
  rw [e] at m
  exact Fifo.Depth.survives _ f n m

theorem Only.rings (a : Only w) : Stripe.rings (board w) := by
  obtain ⟨j,h⟩ := nearest w
  apply h.found.answer.mpr
  have z := h.2.2
  rw [present,Bool.or_eq_true,decide_eq_true_eq] at z
  rcases z with c|rfl
  · exact a _ c
  exact (endRoom _).2.1

theorem Avoid.quiet (a : Avoid w) (h : ∃i,input w i=true) : Stripe.quiet (board w) := by
  obtain ⟨j,v⟩ := nearest w
  apply v.quiet
  have z := v.2.2
  rw [present,Bool.or_eq_true,decide_eq_true_eq] at z
  rcases z with c|rfl
  · exact a _ c
  obtain ⟨i,t⟩ := h
  exact (Bool.false_ne_true ((v.2.1 i (Nat.lt_trans (inputBound t) (endRoom w).1)).symm.trans t)).elim

theorem exactAlarm (a : Domain w) : rings (board w) ↔ Port.drains w := by
  by_cases b : Only w
  · exact iff_of_true b.rings b.drains
  have e : ∃i,input w i=true := Classical.byContradiction fun g => b (fun i l => (g ⟨i,l⟩).elim)
  obtain ⟨l,q⟩ := a.resolve_left b
  exact iff_of_false (fun ⟨t,h⟩ => q.quiet e t h) (q.live l e)

end Rule30.ForwardLoom.Bobbin.Stripe
