import Rule30.BobbinLogicTailMirrorLatchStream

/-! At any split, the population is precisely the partial sum.
The still unread instructions have their original literal marker
words, with no new encodings of either data or pending commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
open Action (act below rep)
set_option Elab.async false

theorem halves (n : Nat) (u v : Word) :
    firstSide n (u++v)=firstSide (n+u.length) v++firstSide n u ∧
    lastSide n (u++v)=lastSide n u++lastSide (n+u.length) v := by
  induction u generalizing n with
  | nil => simp [firstSide,lastSide]
  | cons b u ih =>
    obtain ⟨l,r⟩ := ih (n+1)
    simp [firstSide,lastSide,l,r,List.append_assoc,show n+1+u.length=n+(u.length+1) by omega]

theorem initial {p q u v s t : Tape} (h : Sends (p++u) s (q++v) t)
    (e : p.length=q.length) : Sends p s q (below s p) := by
  have g := h.1
  rw [Action.extend] at g
  exact ⟨(List.append_inj g ((Action.length _ _).trans e)).1,rfl⟩

theorem prefixGap {s t : Tape} (n i : Nat) (e : i≤n) (v : Tape)
    (k : s.length=t.length) :
    Sends (pad i) (Drift.convert (pad n++s) (rep waitIn n++t) v)
      (rep waitIn i) (below (Drift.convert (pad n++s) (rep waitIn n++t) v) (pad i)) ∧
    Sends (rep waitOut i) (Drift.convert (rep waitOut n++s) (pad n++t) v)
      (pad i) (below (Drift.convert (rep waitOut n++s) (pad n++t) v) (rep waitOut i)) := by
  have a := Drift.realizes (pad n++s) (rep waitIn n++t) v
    (by rw [List.length_append,List.length_append,padSize,(widths n).1,k])
  have b := Drift.realizes (rep waitOut n++s) (pad n++t) v
    (by rw [List.length_append,List.length_append,padSize,(widths n).2,k])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  have d : pad (i+j)=pad i++pad j := by rw [pad,pad,pad,Nat.mul_add,Drift.flat.add]
  rw [d,rep.add,List.append_assoc,List.append_assoc] at a b
  constructor
  · simpa only [d,rep.add,List.append_assoc] using initial a (by rw [padSize,(widths i).1])
  simpa only [d,rep.add,List.append_assoc] using initial b (by rw [padSize,(widths i).2])

def liveLeft (i n : Nat) (b : Bool) :=
  below (nw n) (pad i)++cell b++below (sw n) (rep waitOut i)
def liveRight (i n : Nat) (b : Bool) :=
  below (ne n) (pad i)++cell b++below (se n) (rep waitOut i)

theorem unread (i n : Nat) (e : i≤n) (b : Bool) :
    Sends (pad i) (left n b) (pad i) (liveLeft i n b) ∧
    Sends (pad i) (right n b) (pad i) (liveRight i n b) := by
  exact ⟨(((prefixGap (s:=flat 12) (t:=leftIn) n i e lead rfl).1.join
    (waiting i b)).join (prefixGap (s:=leftOut) (t:=quiet) n i e west rfl).2),
    (((prefixGap (s:=quiet) (t:=rightIn) n i e east rfl).1.join
    (waiting i b)).join (prefixGap (s:=rightOut) (t:=flat 12) n i e trail rfl).2)⟩

def westAt (i : Nat) : Nat → Word → Tape
  | _,[] => []
  | n,b::t => westAt i (n+1) t++liveLeft i n b
def eastAt (i : Nat) : Nat → Word → Tape
  | _,[] => []
  | n,b::t => liveRight i n b++eastAt i (n+1) t

theorem unspent (i n : Nat) (e : i≤n) (t : Word) :
    Sends (pad i) (firstSide n t) (pad i) (westAt i n t) ∧
    Sends (pad i) (lastSide n t) (pad i) (eastAt i n t) := by
  induction t generalizing n with
  | nil => exact ⟨Sends.empty _,Sends.empty _⟩
  | cons b t ih =>
    obtain ⟨l,r⟩ := ih (n+1) (by omega)
    exact ⟨l.join (unread i n e b).1,(unread i n e b).2.join r⟩

def stage (i n : Nat) (v : Word) :=
  westAt i i v++register n++eastAt i i v

theorem split (n : Nat) (u v : Word) :
    turns ⟨4,board n (u++v)⟩ (20*u.length)=⟨4,stage u.length (total n u) v⟩ := by
  obtain ⟨l,r⟩ := halves 0 u v
  rw [Nat.zero_add] at l r
  have y : board n (u++v)=firstSide u.length v++board n u++lastSide u.length v := by
    simp only [board,l,r,List.append_assoc]
  obtain ⟨a,b⟩ := unspent u.length u.length (by omega) v
  have f := (a.join (complete n u)).join b
  rw [y,Spool.held f.1]
  exact congrArg (State.mk 4) f.2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
