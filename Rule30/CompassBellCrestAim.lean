import Rule30.CompassBellCrestChronology

/-!
Use the next-write address already present in the reader. A fixed
delay allows the decision at ray 11 to reach the master record.
The distance selected by this address never decreases. There is no
separate balance, clock level or pulse label in this selection.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Port.Signal (steps)

theorem Job.none {c : Job} {B : Nat} {d : Word} {p : Target} {x : Row}
    (h : c.peek d x=none) : (c.advance B d p x).rear=c.rear := by
  rw [Job.advance]
  split
  · rename_i hit
    cases e : c.more with
    | succ q => rfl
    | zero =>
      cases f : c.again with
      | some z => obtain ⟨a,b⟩ := z; rfl
      | none => simp [Job.peek,e,f,hit] at h
  rfl

namespace Reader
variable (r : Reader)

theorem steady {t u : Nat} (l : t≤u)
    (h : ∀ k, t≤k → k<u → r.scan k=none) :
    (r.state t).rear=(r.state u).rear := by
  induction u with
  | zero => rw [show t=0 by omega]
  | succ u ih =>
    by_cases e : t=u+1
    · rw [e]
    rw [ih (by omega) (fun k a b => h k a (by omega)),state,
      Job.none (h u (by omega) (by omega))]

theorem found {j n t : Nat} (e : r.scan t=some (j,n)) : (r.state t).rear=n := by
  rw [scan,Job.peek] at e
  split at e
  · rw [Option.some.injEq,Prod.mk.injEq] at e
    exact e.2
  contradiction

theorem onwards (t : Nat) : (r.state t).rear≤(r.state (t+1)).rear := by
  cases e : r.scan t with
  | none => rw [state,Job.none e];exact Nat.le_refl _
  | some a =>
    obtain ⟨j,n⟩ := a
    rw [r.after e,r.found e,prepare]
    split
    · dsimp;omega
    split <;> exact Nat.le_add_right _ _

def aim (t : Nat) := (r.state (t-delay r.data)).rear

def depth (t : Nat) := 6*(r.scale+r.aim t-1)-1

def post (t : Nat) := distance r.data (r.depth t)

theorem monotone (t : Nat) : r.post t≤r.post (t+1) := by
  have h : r.aim t≤r.aim (t+1) := by
    rw [aim,aim]
    by_cases e : t+1≤delay r.data
    · rw [Nat.sub_eq_zero_of_le e,Nat.sub_eq_zero_of_le (by omega : t≤delay r.data)]
      exact Nat.le_refl _
    rw [show t+1-delay r.data=t-delay r.data+1 by omega]
    exact r.onwards _
  have l : r.depth t≤r.depth (t+1) := by unfold depth;omega
  rcases Nat.lt_or_eq_of_le l with a|a
  · have e := (Port.carry r.data).earlier a
    unfold post distance
    omega
  rw [post,post,a];exact Nat.le_refl _

theorem walk (t : Nat) :
    time r.post t<time r.post (t+1) ∧
    site r.data r.post (t+1)-site r.data r.post t≤↑(time r.post (t+1))-↑(time r.post t) ∧
    site r.data r.post t-site r.data r.post (t+1)≤↑(time r.post (t+1))-↑(time r.post t) := by
  have := r.monotone t
  unfold site time
  omega

end Reader

def Window (B : Nat) (d : Word) (p : Target) (w : Word) (j t : Nat) :=
  t≤sent B d p w j ∧ ∀ i<j, sent B d p w i<t

variable {B : Nat} {d w : Word} (s : Ready B d w) (p : Target)
include s

theorem Ready.focus {j t : Nat} (h : Window B d p w j t) :
    (reader B d p w).aim t=j+(steps p w j).length := by
  rw [Reader.aim,show (reader B d p w).data=d from rfl]
  have u := h.1
  unfold sent at u
  apply Eq.trans _ ((reader B d p w).found (s.opening p j))
  apply (reader B d p w).steady (by omega)
  intro k lo hi
  rcases s.exhaustive p k with a|⟨i,rfl⟩
  · exact a
  have l : i<j := by
    rcases Nat.lt_trichotomy i j with v|rfl|v
    · exact v
    · omega
    have x := s.ordered p v
    unfold sent at x
    omega
  have f := h.2 i l
  unfold sent at f
  omega

theorem Ready.aimed {j t : Nat} (ne : steps p w j≠[]) (h : Window B d p w j t) :
    (reader B d p w).depth t+1=top B p w j ∧
    Port.margin d≤(reader B d p w).depth t+12 := by
  have l := List.length_pos_iff.mpr ne
  have v := s.positive
  have a := s.enough
  rw [Reader.depth,s.focus p h,show (reader B d p w).scale=B from rfl,top,rank]
  omega

theorem Ready.window (t : Nat) : ∃ j, Window B d p w j t := by
  suffices ∀ m, t≤sent B d p w m → ∃ j, Window B d p w j t from
    this t (Nat.le_trans (s.enoughTime p t) (Nat.le_add_right _ _))
  intro m le
  induction m with
  | zero => exact ⟨0,le,by intro i hi; omega⟩
  | succ m ih =>
    by_cases h : t≤sent B d p w m
    · exact ih h
    refine ⟨m+1,le,?_⟩
    intro i l
    by_cases e : i=m
    · rw [e];omega
    have q := s.ordered p (show i<m by omega)
    unfold sent at *
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
