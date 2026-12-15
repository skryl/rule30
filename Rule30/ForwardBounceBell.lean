import Rule30.ForwardBounceRead

/-!
The rear pair never stops. Its first bell is the first empty read,
with no inspection of the input's edge or length. Each subsequent
search emits exactly one bell. The index below counts the events
for the proof and is never inspected by the controller.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (launch)

inductive Survey (H : Search) : Desk → Desk → Prop
  | last {a b} : Read H a none b → Survey H a b
  | step {a b c h} : Read H a (some h) b → Survey H b c → Survey H a c

inductive Beat (H : Search) (a : Desk) : Nat → Desk → Prop
  | first {b} : Survey H a b → Beat H a 0 b
  | next {b c i k} : Beat H a i b → H b c k → Beat H a (i+1) c

def ring (H : Search) (a : Desk) : Bells := fun t => ∃ i b, Beat H a i b ∧ b.time=t

variable {O d n j : Nat} {H : Search} {Ready : Desk → Prop}
  {a b c : Desk} {w : Word}

theorem Survey.unique (f : Follows O d H Ready) (h : Survey H a b) (g : Survey H a c) :
    b=c := by
  induction h generalizing c with
  | last h =>
    cases g with
    | last k => exact (h.unique f k).2
    | step k _ => have := (h.unique f k).1;contradiction
  | step h _ ih =>
    cases g with
    | last k => have := (h.unique f k).1;contradiction
    | step k l =>
      obtain rfl := (h.unique f k).2
      exact ih l

theorem Beat.unique (f : Follows O d H Ready) (h : Beat H a j b) (g : Beat H a j c) :
    b=c := by
  induction h generalizing c with
  | first h =>
    cases g with
    | first k => exact h.unique f k
  | next _ l ih =>
    cases g with
    | next k m =>
      obtain rfl := ih k
      exact (f.unique l m).1

theorem Follows.survey (f : Follows O d H Ready) (g : Ready a)
    (h : O+a.time=point false n w) :
    ∃ b, Survey H a b ∧ Ready b ∧ O+b.time=8*scale n w := by
  induction w generalizing n a with
  | nil =>
    obtain ⟨b,r,p,q⟩ := f.endmark g h
    exact ⟨_,.last r,p,q⟩
  | cons bit w ih =>
    obtain ⟨b,r,p,q⟩ := f.pop g h
    obtain ⟨c,s,i,m⟩ := ih p q
    rw [scale,level_pop]
    exact ⟨_,.step r s,i,m⟩

theorem Follows.beat (f : Follows O d H Ready) (g : Ready a)
    (h : O+a.time=point false n w) (j : Nat) :
    ∃ b, Beat H a j b ∧ Ready b ∧ O+b.time=8*scale n w*2^j := by
  induction j with
  | zero =>
    obtain ⟨b,r,p,q⟩ := f.survey g h
    rw [Nat.pow_zero,Nat.mul_one]
    exact ⟨_,.first r,p,q⟩
  | succ j ih =>
    obtain ⟨b,r,p,q⟩ := ih
    have e : 2^(3+level n w+j)=8*scale n w*2^j := by
      rw [Nat.pow_add,Nat.pow_add];rfl
    have l : AtLevel (O+b.time) (3+level n w+j) :=
      ⟨0,by rw [q,e];simp⟩
    obtain ⟨c,s,i,m⟩ := f.obtainNext p l
    refine ⟨_,.next r s,i,?_⟩
    rw [m,q,e,Nat.pow_succ,←Nat.mul_assoc];omega

theorem Follows.schedule (f : Follows (launch 0 w) d H Ready) (g : Ready a)
    (h : a.time=1) : Schedule (ring H a) (launch 0 w) (scale 0 w) := by
  have i : launch 0 w+a.time=point false 0 w := by rw [h];rfl
  intro t
  constructor
  · rintro ⟨k,b,r,rfl⟩
    obtain ⟨c,s,_,m⟩ := f.beat g i k
    rw [r.unique f s]
    exact ⟨k,m⟩
  rintro ⟨k,e⟩
  obtain ⟨c,s,_,m⟩ := f.beat g i k
  exact ⟨k,c,s,by omega⟩

end Rule30.ForwardBounce
