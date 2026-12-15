import Rule30.WatchHeadBeaconMachine

/-!
These are exact equivalences for a restarted moving observer.
It uses a bound on the left support, a binary width and selected
ROM count bits. Neither a prepared sequence of times nor a source
configuration is supplied. No unrestricted word test is claimed.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (someUpTo anyBound)
open HeadEmitter (Book markedAt)
open CTS (Config halted)
open Ruler (frame)

def test (f : Row → Bool) : Nat → Row → Nat → Nat → Bool
  | 0, x, _, t => decide (t=0) && f x
  | k+1, x, B, t => someUpTo t fun a =>
    eventAt x B a && test f k (frame x a) (B+2*a) (t-a)

def trial (f : Row → Bool) (x : Row) (B t : Nat) := someUpTo t fun k => test f k x B t

theorem actual {p : Book} {z : Word} {v : Config (machine p z)} {x : Row} {B : Nat}
    (h : State v x B) {f : Row → Bool} {m t : Nat} (a : test f m x B t=true) :
    State (iterateSource CTS.next v m) (frame x t) (B+2*t) ∧ f (frame x t)=true := by
  induction m generalizing v x B t with
  | zero =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [a.1,Ruler.origin,Nat.mul_zero,Nat.add_zero]
    exact ⟨h,a.2⟩
  | succ m ih =>
    simp only [test,anyBound,Bool.and_eq_true] at a
    obtain ⟨b,l,e,g⟩ := a
    have y := ih (nextState h e) g
    rw [←Ruler.add,Nat.add_sub_of_le l,show B+2*b+2*(t-b)=B+2*t by omega] at y
    exact y

theorem witness {p : Book} {z : Word}
    (F : Config (machine p z) → Prop) (f : Row → Bool)
    (ok : ∀ {v x B},State v x B → (f x=true ↔ F v))
    {v : Config (machine p z)} {x : Row} {B : Nat} (h : State v x B)
    {m : Nat} (a : F (iterateSource CTS.next v m)) :
    ∃ k t,32*k≤t ∧ test f k x B t=true := by
  induction m generalizing v x B with
  | zero => exact ⟨0,0,Nat.le_refl _,(ok h).mpr a⟩
  | succ m ih =>
    by_cases e : halted v
    · rw [iterateSource,show CTS.next v=v by rw [CTS.next,e]] at a
      exact ih h a
    obtain ⟨d,e⟩ := liveStep h e
    obtain ⟨k,t,l,g⟩ := ih (nextState h e) a
    have pos := positive h e
    refine ⟨k+1,d+t,by omega,?_⟩
    simp only [test,anyBound,Bool.and_eq_true]
    exact ⟨d,by omega,e,by rwa [Nat.add_sub_cancel_left]⟩

theorem observer (p : Book) (r : Word → Word) (u : Word) (d : 0<(r u).length)
    (F : Config (machine p (r u)) → Prop) (f : Row → Bool)
    (ok : ∀ {v x B},State v x B → (f x=true ↔ F v)) :
    Halts CTS.next F (CTS.initial (machine p (r u)) u) ↔
      ∃ t,trial f ((encoding p r).row u) (bound (r u) u) t=true := by
  simp only [trial,anyBound]
  constructor
  · rintro ⟨m,a⟩
    obtain ⟨k,t,l,g⟩ := witness F f ok (init p r u d) a
    exact ⟨t,k,by omega,g⟩
  rintro ⟨_,m,_,a⟩
  obtain ⟨s,g⟩ := actual (init p r u d) a
  exact ⟨m,(ok s).mp g⟩

theorem marked (p : Book) (r : Word → Word) (u : Word) (d : 0<(r u).length) :
    Halts CTS.next (Marked p) (CTS.initial (machine p (r u)) u) ↔
      ∃ t,trial markedAt ((encoding p r).row u) (bound (r u) u) t=true :=
  observer p r u d _ _ (fun h => (controls h).2.1)

theorem emptyTape (p : Book) (r : Word → Word) (u : Word) (d : 0<(r u).length) :
    Halts CTS.next halted (CTS.initial (machine p (r u)) u) ↔
      ∃ t,trial (fun x => x 12) ((encoding p r).row u) (bound (r u) u) t=true :=
  observer p r u d _ _ (fun h => (controls h).1)

end Rule30.HeadBeacon
