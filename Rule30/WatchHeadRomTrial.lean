import Rule30.WatchHeadRomCheck

/-!
An external moving observer with no program parameters. It
restarts after each verified event and compares whole finite
bands. Unrecognized occurrences of the same signals carry no
control meaning. This is not an unrestricted pattern detector.
-/
namespace Rule30.HeadRom
open HeadPilot (q)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (someUpTo anyBound)
open Plan (Target)
open CTS (Config initial halted next)

def test (f : Row → Bool) : Nat → Row → Nat → Bool
  | 0, x, t => decide (t=0) && f x
  | k+1, x, t => someUpTo t fun a => eventAt x a && test f k (q.after x a) (t-a)

def trial (f : Row → Bool) (x : Row) (ticks : Nat) :=
  decide (ticks%32=0) && someUpTo (ticks/32) fun k => test f k x (ticks/32)

theorem actual {p : Target} (n : p.prog.size=4) {u : Word} {c : Config p.prog} {x : Row}
    (h : State (p:=p) u c x) {f : Row → Bool} {m t : Nat} (a : test f m x t=true) :
    State (p:=p) u (iterateSource next c m) (q.after x t) ∧ f (q.after x t)=true := by
  induction m generalizing c x t with
  | zero =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [a.1,q.origin]
    exact ⟨h,a.2⟩
  | succ m ih =>
    simp only [test,anyBound,Bool.and_eq_true,checked] at a
    obtain ⟨b,l,e,g⟩ := a
    have z := ih (nextState n h e) g
    rw [←q.plus,Nat.add_sub_of_le l] at z
    exact z

theorem witness {p : Target} (n : p.prog.size=4) {u : Word}
    (F : Config p.prog → Prop) (f : Row → Bool)
    (ok : ∀ {c x},State (p:=p) u c x → (f x=true ↔ F c))
    {c : Config p.prog} {x : Row} (h : State (p:=p) u c x)
    {m : Nat} (a : F (iterateSource next c m)) :
    ∃ k t,k≤t ∧ test f k x t=true := by
  induction m generalizing c x with
  | zero => exact ⟨0,0,Nat.le_refl _,(ok h).mpr a⟩
  | succ m ih =>
    by_cases z : halted c
    · rw [iterateSource,show next c=c by rw [next,z]] at a
      exact ih h a
    obtain ⟨d,e⟩ := available h z
    obtain ⟨k,t,l,g⟩ := ih (nextState n h e) a
    have pos := (progress e).1
    refine ⟨k+1,d+t,by omega,?_⟩
    simp only [test,anyBound,Bool.and_eq_true,checked]
    exact ⟨d,by omega,e,by rwa [Nat.add_sub_cancel_left]⟩

theorem observer {p : Target} (n : p.prog.size=4) (u : Word)
    (F : Config p.prog → Prop) (f : Row → Bool)
    (ok : ∀ {c x},State (p:=p) u c x → (f x=true ↔ F c)) :
    Halts next F (initial p.prog u) ↔ ∃ t,trial f ((encoding p).row u) t=true := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,anyBound]
  constructor
  · rintro ⟨m,a⟩
    obtain ⟨k,t,l,g⟩ := witness n F f ok (init p u) a
    exact ⟨32*t,by omega,k,by omega,by rwa [show 32*t/32=t by omega]⟩
  rintro ⟨_,_,m,_,a⟩
  obtain ⟨s,z⟩ := actual n (init p u) a
  exact ⟨m,(ok s).mp z⟩

theorem marked (p : Target) (n : p.prog.size=4) (u : Word) :
    Halts next p.marked (initial p.prog u) ↔
      ∃ t,trial (fun x => read x 0) ((encoding p).row u) t=true :=
  observer n u _ _ (fun h => (controls h).2.1)

theorem emptyTape (p : Target) (n : p.prog.size=4) (u : Word) :
    Halts next halted (initial p.prog u) ↔
      ∃ t,trial (fun x => x 12) ((encoding p).row u) t=true :=
  observer n u _ _ (fun h => (controls h).1)

end Rule30.HeadRom
