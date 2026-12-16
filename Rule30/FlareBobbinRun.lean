import Rule30.FlareBobbinParser

/-! Iterate one-position pops on a single moving clock. Exhaustion agrees with the ordinary five-rule program on every initial tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {c : Clock} {s y : Memory} {k i j t n : Nat}

open ForwardLoom.Bobbin.Fifo (turn send pre read)
open HiddenTile.Ivy.Fifo (line)

def after (s : Memory) : Nat → Memory
  | 0 => s
  | i+1 => removeOne (after s i)

theorem plus (s : Memory) (i j : Nat) :
    after s (i+j)=after (after s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,after,ih];rfl

theorem generation (xs ys : Tape) (q : Digit) :
    after ⟨q,xs++ys⟩ xs.length=pre ys (send q xs) := by
  induction xs generalizing q ys with
  | nil => simp [after,pre,ForwardLoom.Bobbin.Fifo.send.nil]
  | cons r xs ih =>
    rw [List.length_cons,List.cons_append,ForwardLoom.Bobbin.Fifo.send.cons,Nat.add_comm,plus]
    change after ⟨advanceTag q r,(xs++ys)++appendDigits q r⟩ xs.length=_
    rw [List.append_assoc,ih,ForwardLoom.Bobbin.Fifo.pre.assoc]

theorem round (s : Memory) : after s s.ones.length=turn s := by
  obtain ⟨q,xs⟩ := s
  simpa using generation xs [] q

def cutoff (s : Memory) : Nat → Nat
  | 0 => 0
  | i+1 => cutoff s i+(turns s i).ones.length

theorem boundary (s : Memory) (i : Nat) : after s (cutoff s i)=turns s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cutoff,plus,ih,round]
    rfl

theorem emptyLater (e : (after s i).ones=[]) (l : i≤j) :
    (after s j).ones=[] := by
  induction l with
  | refl => exact e
  | step l ih =>
    rw [after]
    unfold removeOne ForwardLoom.Bobbin.Fifo.pop
    rw [ih]
    exact ih

theorem draining (s : Memory) : drains s ↔ ∃ k,(after s k).ones=[] := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,by rw [boundary s i];exact h⟩
  rintro ⟨k,h⟩
  apply Classical.byContradiction
  intro v
  have bound (i : Nat) : i≤cutoff s i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have q : 0<(turns s i).ones.length :=
        List.length_pos_iff.mpr (fun z => v ⟨i,z⟩)
      rw [cutoff];omega
  have g := emptyLater h (bound k)
  rw [boundary] at g
  exact v ⟨k,g⟩

def time (s : Memory) (i : Nat) := age i (after s i)-age 0 s

theorem reached (e : c.E=age 0 s) (i : Nat) :
    Ready c i (time s i) (after s i) := by
  induction i with
  | zero =>
    rw [time,after,Nat.sub_self]
    exact start e
  | succ i ih =>
    have g := increasing i (after s i)
    have a := grows (after s i)
    obtain ⟨p,l⟩ := ih
    rw [Ready,time,after,capacity]
    unfold capacity at l
    exact ⟨by omega,by omega⟩

theorem moves (e : c.E=age 0 s) (i : Nat) :
    (∀ j y,parse c (c.row (time s i)) j y=true ↔ i=j ∧ y=after s i) ∧
    (∀ d,Move c (c.row (time s i)) d ↔
      (after s i).ones≠[] ∧ 0<d ∧ time s i+d=time s (i+1)) := by
  have h := reached e i
  have g := increasing i (after s i)
  have a := (reached e (i+1)).1
  rw [after] at a
  refine ⟨parsed h.1 h.2,?_⟩
  intro d
  constructor
  · intro v
    obtain ⟨p,b,_⟩ := transition h
    obtain ⟨u,l,_⟩ := b d v
    exact ⟨p.mp ⟨_,v⟩,u,by omega⟩
  rintro ⟨b,l,q⟩
  have z := h.1
  exact ⟨i,after s i,(parsed h.1 h.2 ..).mpr ⟨rfl,rfl⟩,b,by omega⟩


inductive Visit (c : Clock) : Nat → Prop
  | initial : Visit c 0
  | later {u d : Nat} (prior : Visit c u) (m : Move c (c.row u) d) : Visit c (u+d)

def stopped (c : Clock) :=
  ∃ t,Visit c t ∧ ¬∃ d,Move c (c.row t) d

theorem valid (e : c.E=age 0 s) (v : Visit c t) : ∃ i,t=time s i := by
  induction v with
  | initial => exact ⟨0,by rw [time,after,Nat.sub_self]⟩
  | @later u d _ m ih =>
    obtain ⟨i,rfl⟩ := ih
    exact ⟨i+1,((moves e i).2 d |>.mp m).2.2⟩

theorem progress (e : c.E=age 0 s) (i : Nat) :
    Visit c (time s i) ∨ stopped c := by
  induction i with
  | zero => rw [time,after,Nat.sub_self];exact .inl .initial
  | succ i ih =>
    rcases ih with h|h
    · by_cases z : ∃ d,Move c (c.row (time s i)) d
      · obtain ⟨d,g⟩ := z
        have v := Visit.later h g
        rw [((moves e i).2 d |>.mp g).2.2] at v
        exact .inl v
      exact .inr ⟨_,h,z⟩
    exact .inr h

theorem correspondence (e : c.E=age 0 s) : drains s ↔ stopped c := by
  rw [draining]
  constructor
  · rintro ⟨i,p⟩
    rcases progress e i with v|v
    · exact ⟨_,v,fun g => (transition (reached e i)).1.mp g p⟩
    exact v
  rintro ⟨t,r,g⟩
  obtain ⟨i,rfl⟩ := valid e r
  exact ⟨i,Classical.byContradiction (fun p => g ((transition (reached e i)).1.mpr p))⟩

theorem halt (w : Word) (e : c.E=age 0 (scan 0 w)) :
    (∃ t,HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source w t=[]) ↔ stopped c :=
  (ForwardLoom.Bobbin.Fifo.halt w).trans (correspondence e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin
