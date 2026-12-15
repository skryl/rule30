import Rule30.ForwardWeaveAlarm
import Rule30.ForwardWeaveVisit

/-!
Each data relay appends the previously saved bit to the broad stream,
then hands the newly decoded bit to its successor. At the terminal
the pending bit is ignored. This removes the tentative zero.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

variable {p : Program} {w u v : Word} {c d : Post p w} {b : Digit}
  {x : Nat → Field} {n l : Nat} {r : Port p w}

def digits (x : Nat → Field) (i : Nat) := (x i).digit

inductive Load : Post p w → Digit → (Nat → Field) → Nat → Port p w → Prop
  | finish {c b x r} :
    c.Send r.post none (digits x) r.input → r.slot=⟨0,p.positive⟩ →
    Load c b x (station p c.rank) r
  | more {c b x a d y l r} :
    c.Send d (some a) (put b x) y → Load d (some a) y l r → Load c b x l r

theorem Load.unique {k : Nat} {z : Port p w} (f : Load c b x l r) (g : Load c b x k z) :
    l=k ∧ r=z := by
  induction f with
  | @finish c b x r a n =>
    cases g with
    | finish e v =>
      obtain ⟨h,_,t⟩ := a.unique e
      have d := n.trans v.symm
      cases z
      cases r
      simp only at h t d
      subst_vars
      exact ⟨rfl,rfl⟩
    | more e _ => cases a.choice.symm.trans e.choice
  | more a _ ih =>
    cases g with
    | finish e _ => cases a.choice.symm.trans e.choice
    | more e u =>
      obtain ⟨rfl,h,rfl⟩ := a.unique e
      obtain rfl := Option.some.inj h
      exact ih u

structure Ready (l : Nat) (r : Port p w) (u : Word) : Prop where
  bound : ForwardWave.first p≤l
  west : l<station p r.post.rank
  start : r.Represents (CTS.initial p u)
  sender : ∃ c : Post p w, l=station p c.rank ∧ c.Gate r.post 1 ∧ r.post.rank=c.rank+2

theorem atEnd (h : c.End n) (b : Digit)
    (e : ∀ i, x i=wideStream (2^(3*n+4)) u (c.time i)) :
    ∃ l r, Load c b x l r ∧ Ready l r u := by
  obtain ⟨d,y,f⟩ := c.transmit (digits x)
  rw [h.done] at f
  obtain ⟨z,k⟩ := h.finish f
  let r : Port p w := ⟨d,⟨0,p.positive⟩,y⟩
  refine ⟨_,r,.finish f rfl,ForwardWave.reaches p _,ForwardWave.deeper p f.link.deeper,
    ⟨k,rfl,?_⟩,c,rfl,f.link.toGate,?_⟩
  change y=stream u
  have a : ∀ i, digits x i=stream u (interval (2^d.rank) (c.time i)) := by
    intro i
    rw [digits,e,z]
    rfl
  have l := f.link.inherit (fun s => stream u (interval (2^d.rank) s)) a
  · exact funext fun i => (l i).trans (congrArg (stream u) (pure k i))
  change d.rank=c.rank+2
  rw [z,h.rank]

theorem loaded (h : c.Open n v) (b : Digit)
    (e : ∀ i, x i=wideStream (2^(3*(n+v.length)+4)) u (c.time i)) :
    ∃ l r, Load c b x l r ∧ Ready l r (u++b.toList++v) := by
  induction v generalizing n c u b x with
  | nil =>
    have g := h.earlyEnough (k:=3*(n+([]:Word).length)+4) (by simp)
    obtain ⟨d,y,f⟩ := c.transmit (put b x)
    rw [h.extra] at f
    have a := f.link.inherit _ (filled g e b)
    obtain ⟨l,r,z,t⟩ := atEnd (h.drain f) (some false) a
    rw [List.append_nil]
    exact ⟨l,r,.more f z,t⟩
  | cons a v ih =>
    have g := h.earlyEnough (k:=3*(n+(a::v).length)+4) (by simp;omega)
    obtain ⟨d,y,f⟩ := c.transmit (put b x)
    rw [h.bit] at f
    have z := f.link.inherit _ (filled g e b)
    rw [List.length_cons,show n+(v.length+1)=n+1+v.length by omega] at z
    obtain ⟨l,r,d',t⟩ := ih (h.pop f) (some a) z
    rw [List.append_assoc _ (Option.toList (some a))] at t
    exact ⟨l,r,.more f d',t⟩

end Rule30.ForwardWeave
