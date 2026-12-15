import Rule30.CompassBellTrio
import Rule30.ForwardScout

/-!
A Bell contact from two neighboring cells. The pair follows 01
west. A temporary pair starts afresh at the source on a later
strobe. It can reach the first pair successfully just when the
new blank interval is strictly deeper.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open HeadPilot (q live)
open Ring.Peak (level gap)
open ForwardLocal (Locate)
open ForwardPulse (rail)
open ForwardDelay (view)
open ForwardScout (good hit miss)

def depth (s : Nat) := q.distance (level s)
def lag (s : Nat) := depth s/2
def side (s : Nat) := decide (depth s%2=1)
def eye (x : Row) (h : Nat) := view x h (rail (-2) h)

variable {s t n : Nat}

theorem contact (a : 0<s) :
    live s (-2)=true ∧ HeadContact.Stops (live s) (-2) (depth s) := by
  obtain ⟨m,n⟩ := Ring.Peak.tapped a
  obtain ⟨p,u⟩ := (q.blank ..).mp m
  obtain ⟨e,f,_⟩ := q.geometry (level s)
  change _ ∧ HeadContact.Stops (live s) q.source (q.distance (level s))
  refine ⟨p,?_⟩
  rw [HeadContact.stops_iff p e,HeadContact.Clear,f]
  exact ⟨u,n⟩

theorem early (s : Nat) : lag s<32*gap s := q.promptly _

theorem locate (a : 0<s) (u : n≤lag s) :
    Locate n (eye (live s) n) (lag s) (eye (live s) (lag s)) (side s) := by
  have t := (contact a).2.contact (contact a).1
  induction d : lag s-n generalizing n with
  | zero =>
    rw [show n=lag s by omega]
    have q := ForwardPulse.pair (live s) (-2) (lag s)
    by_cases e : depth s%2=0
    · have j := t.2
      rw [if_pos e] at j
      rw [side,decide_eq_false (by omega)]
      exact .right (q.2.trans j)
    have j := t.2
    rw [if_neg e] at j
    rw [side,decide_eq_true (by omega)]
    exact .left (q.2.trans j.2) (q.1.trans j.1)
  | succ m ih =>
    have e : n<lag s := by omega
    have j := t.1 n e
    have q := ForwardPulse.pair (live s) (-2) n
    refine .go (q.2.trans j.2) (q.1.trans j.1) ?_
    unfold eye
    rw [ForwardDelay.move,show rail (-2) n+ -2=rail (-2) (n+1) by unfold rail;omega]
    exact ih (by omega) (by omega)

theorem deeper (g : 0<t) (e : depth s<depth t) :
    hit (lag s) (side s) (live t) := by
  obtain ⟨u,v⟩ := (contact g).2.contact (contact g).1
  intro i hi
  unfold lag at hi
  by_cases k : i<depth t/2
  · exact ⟨(u i k).2,fun _ => (u i k).1⟩
  have k' : depth t%2≠0 := by omega
  rw [if_neg k'] at v
  have p0 : depth s%2≠1 := by omega
  rw [show i=depth t/2 by omega]
  refine ⟨v.2,?_⟩
  unfold lag side
  rw [decide_eq_false p0]
  rintro (d|d)
  · omega
  contradiction

theorem shallow (g : 0<t) (e : depth t≤depth s) :
    miss (lag s) (side s) (live t) (lag t) := by
  obtain ⟨u,v⟩ := (contact g).2.contact (contact g).1
  refine ⟨by unfold lag; omega,?_,?_⟩
  · unfold good lag side
    rintro ⟨r,w⟩
    by_cases k : depth t%2=0
    · rw [if_pos k] at v
      rw [v] at r
      contradiction
    rw [if_neg k] at v
    have z := w (by
      by_cases c : depth t/2=depth s/2
      · exact Or.inr (decide_eq_true (by omega))
      exact Or.inl c)
    rw [v.1] at z
    contradiction
  intro i hi
  exact ⟨(u i hi).2,fun _ => (u i hi).1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Route
