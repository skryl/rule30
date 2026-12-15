import Rule30.ForwardBeatAbove

/-!
An interval starts when the front begins coasting to the right.
It includes both readings only if the second occurs before the
next change of leg. All tests are on the same two adjacent rays.
-/
namespace Rule30.ForwardBeat
open Rotor.Front.Pair.Compass
open Queue (budget panel data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast level scale)
open ForwardRhythm (Track Edge Active End Read Hit)
open ForwardLocal (now total rate)

def blink (x y : Bool × Bool) := decide (x≠clear ∧ y=clear)

def Inside (d : Nat) (z : Edge) (a : Desk) (t : Nat) (b : Bool) :=
  ∃ r s y, Split d z r s y ∧ now d a≤r ∧ r<s ∧ s<t ∧
    blink (see d a r) (see d a s)=b

def Before (d : Nat) (z : Edge) (t : Nat) :=
  ∀ ⦃r s y⦄, Split d z r s y → t≤r

variable {p : Program} {n O d r s t u : Nat} {w : Word} {z : Edge}
  {x : Desk} {i y : Int} {b c : Bool}

theorem Inside.unique (h : Inside d z x t b) (g : Inside d z x u c) : b=c := by
  obtain ⟨_,_,_,e,_,_,_,j⟩ := h
  obtain ⟨_,_,_,f,_,_,_,k⟩ := g
  obtain ⟨rfl,rfl,_⟩ := e.unique f
  exact j.symm.trans k

theorem Before.exclude (h : Before d z t) (e : Inside d z x t b) : False := by
  obtain ⟨_,_,_,m,_,a,k,_⟩ := e
  have := h m
  omega

theorem Inside.extend (h : Inside d z x t b) (e : t≤u) : Inside d z x u b := by
  obtain ⟨_,_,_,m,i,j,k,l⟩ := h
  exact ⟨_,_,_,m,i,j,Nat.lt_of_lt_of_le k e,l⟩

theorem opening (g : Track p O n w z) (h : Active p O true n w x i) :
    Before (data p).length z (now (data p).length x) := by
  intro r s y f
  obtain ⟨_,_,a,e,_⟩ := ForwardBeat.split g
  obtain ⟨rfl,_,_⟩ := f.unique a
  have k := h.between.2
  omega

theorem empty (g : Track p O n [] z) (h : End p O true n x i) :
    Before (data p).length z (now (data p).length x) := by
  intro r s y f
  obtain ⟨_,_,a,e,_⟩ := ForwardBeat.split g
  obtain ⟨rfl,_,_⟩ := f.unique a
  obtain ⟨v,m,k⟩ := h.ready.seek h.date (ForwardRhythm.last_level ..)
  have l : v.pose.lag=z.port.pose.lag := by
    rw [k.delay,g.placed.delay,show level n []=3*n by simp [level,Queue.limit]]
    rfl
  have u := m.2.count
  rw [l] at u
  have j := total (data p).length x O
  rw [h.date,ForwardRhythm.last,rate] at j
  rw [ForwardRhythm.empty_scale] at e
  change budget _ _+now _ _=140*budget _ _+_ at j
  omega

theorem reading (g : Track p O n w z) (h : Active p O true n w x i)
    {e : Hit} (l : Read (data p).length x i e) :
    Before (data p).length z (now (data p).length (e.out (data p).length)) := by
  cases w with
  | nil =>
    obtain ⟨_,m,_,_,_,k⟩ := h.drain
    obtain rfl := l.unique m
    exact empty g k
  | cons =>
    obtain ⟨_,m,_,_,_,k⟩ := h.pop
    obtain rfl := l.unique m
    exact opening g.pop k

end Rule30.ForwardBeat
