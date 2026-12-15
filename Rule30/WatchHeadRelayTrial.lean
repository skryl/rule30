import Rule30.WatchHeadRelaySeparate

/-!
An exact restarted moving observer for an unrestricted cyclic
tag table. Given the hardware size, the reads use no program,
tape, phase or supplied list of times. Unbounded geometric width
measurement and waiting are still external.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (someUpTo anyBound)
open Plan (Target)
open Ruler (frame)

def State (p : Target) (u : Word) (v : Frame) (x : Row) (B : Nat) :=
  x=row p u v.1 v.2 ∧ Span.covers x B

def test (m : Nat) (f : Row → Bool) : Nat → Row → Nat → Nat → Bool
  | 0, x, _, t => decide (t=0) && f x
  | k+1, x, B, t => someUpTo t fun a =>
    eventAt m x B a && test m f k (frame x a) (B+2*a) (t-a)

def trial (m : Nat) (f : Row → Bool) (x : Row) (B t : Nat) :=
  someUpTo t fun k => test m f k x B t

theorem init (p : Target) (u : Word) :
    State p u (enter p 0 u) ((encoding p).row u) (bound p u) := by
  refine ⟨?_,covered p u⟩
  rw [installed,enter]
  simp [initialRow]

theorem flags {p : Target} {u : Word} {v : Frame} {x : Row} {B : Nat}
    (h : State p u v x B) :
    (alarm (length p) x=true ↔ Hit p v) ∧ (x 12=true ↔ Empty v) := by
  rw [h.1,reports,empty]
  simp [Empty]

theorem nextState {p : Target} {u : Word} {v : Frame} {x : Row} {B t : Nat}
    (h : State p u v x B) (e : eventAt (length p) x B t=true) :
    State p u (step p v) (frame x t) (B+2*t) := by
  obtain ⟨rfl,c⟩ := h
  refine ⟨?_,Span.widened c t⟩
  cases v with
  | mk j w =>
    dsimp only at c e ⊢
    cases w with
    | nil => rw [silence] at e;contradiction
    | cons b w =>
      rw [(unique p u j b w c t).mp e,transition,next]

theorem liveStep {p : Target} {u : Word} {v : Frame} {x : Row} {B : Nat}
    (h : State p u v x B) (a : ¬Empty v) :
    ∃ t,0<t ∧ eventAt (length p) x B t=true := by
  obtain ⟨rfl,c⟩ := h
  cases e : v.2 with
  | nil => exact False.elim (a e)
  | cons b w =>
    rw [e] at c
    exact ⟨_,Nat.lt_of_le_of_lt (Nat.zero_le _) (progress ..),
      (unique _ _ _ _ _ c _).mpr rfl⟩

theorem actual {p : Target} {u : Word} {v : Frame} {x : Row} {B : Nat}
    (h : State p u v x B) {f : Row → Bool} {n t : Nat}
    (a : test (length p) f n x B t=true) :
    State p u (run p v n) (frame x t) (B+2*t) ∧ f (frame x t)=true := by
  induction n generalizing v x B t with
  | zero =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [a.1,Ruler.origin,Nat.mul_zero,Nat.add_zero]
    exact ⟨h,a.2⟩
  | succ n ih =>
    simp only [test,anyBound,Bool.and_eq_true] at a
    obtain ⟨b,l,e,g⟩ := a
    have y := ih (nextState h e) g
    rw [←Ruler.add,Nat.add_sub_of_le l,show B+2*b+2*(t-b)=B+2*t by omega] at y
    exact y

theorem witness {p : Target} {u : Word}
    (F : Frame → Prop) (f : Row → Bool)
    (ok : ∀ {v x B},State p u v x B → (f x=true ↔ F v))
    {v : Frame} {x : Row} {B : Nat} (h : State p u v x B)
    {n : Nat} (a : F (iterateSource (step p) v n)) :
    ∃ k t,k≤t ∧ test (length p) f k x B t=true := by
  induction n generalizing v x B with
  | zero => exact ⟨0,0,Nat.le_refl _,(ok h).mpr a⟩
  | succ n ih =>
    by_cases e : Empty v
    · rw [iterateSource,show step p v=v by rw [step,show v.2=[] from e]] at a
      exact ih h a
    obtain ⟨d,pos,e⟩ := liveStep h e
    obtain ⟨k,t,l,g⟩ := ih (nextState h e) a
    refine ⟨k+1,d+t,by omega,?_⟩
    simp only [test,anyBound,Bool.and_eq_true]
    exact ⟨d,by omega,e,by rwa [Nat.add_sub_cancel_left]⟩

theorem observer (p : Target) (u : Word) (F : Frame → Prop) (f : Row → Bool)
    (ok : ∀ {v x B},State p u v x B → (f x=true ↔ F v)) :
    Halts (step p) F (enter p 0 u) ↔
      ∃ t,trial (length p) f ((encoding p).row u) (bound p u) t=true := by
  simp only [trial,anyBound]
  constructor
  · rintro ⟨n,a⟩
    obtain ⟨k,t,l,g⟩ := witness F f ok (init p u) a
    exact ⟨t,k,l,g⟩
  rintro ⟨_,n,_,a⟩
  obtain ⟨s,g⟩ := actual (init p u) a
  exact ⟨n,(ok s).mp g⟩

theorem marked (p : Target) (u : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog u) ↔
      ∃ t,trial (length p) (alarm (length p)) ((encoding p).row u) (bound p u) t=true :=
  (report p u).trans (observer p u _ _ (fun h => (flags h).1))

theorem emptyTape (p : Target) (u : Word) :
    Halts CTS.next CTS.halted (CTS.initial p.prog u) ↔
      ∃ t,trial (length p) (fun x => x 12) ((encoding p).row u) (bound p u) t=true :=
  (drained p u).trans (observer p u _ _ (fun h => (flags h).2))

end Rule30.HeadRelay
