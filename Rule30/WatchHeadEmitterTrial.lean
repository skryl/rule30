import Rule30.WatchHeadEmitterSeparate

/-!
The moving observer is common to both banks, every classifier
and all input words. The proposed time bounds each finite search.
It restarts the local test and still compares growing bands.
-/
namespace Rule30.HeadEmitter
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (someUpTo anyBound)
open CTS (Config initial halted next)
open Ruler (frame)

def test (f : Row → Bool) : Nat → Row → Nat → Bool
  | 0, x, t => decide (t=0) && f x
  | k+1, x, t => someUpTo t fun a => eventAt x a && test f k (after x a) (t-a)

def trial (f : Row → Bool) (x : Row) (ticks : Nat) :=
  decide (ticks%32=0) && someUpTo (ticks/32) fun k => test f k x (ticks/32)

theorem gates (c : Bool) (p : Catalog) (j : Nat) (w : Word) {u : Nat}
    (h : First (state c p j w) u) :
    let b := signal p j w
    let x := frame (state c p j w) u
    let r := target (HeadRom.launch j w) b
    r≤ -64*↑(HeadRom.launch j w) ∧ x r=true ∧
      frame x 1 r=select x ∧ select x=(c ^^ b) ∧
      x (-10)=(!c && b) ∧ x (-6)=(c && b) ∧
      holds x (-8)=x (-10) ∧ holds x (-3)=x (-6) := by
  rw [(arrival ..).mp h]
  have z : 0<HeadRom.launch j w := Nat.mul_pos (HeadRom.positive j) (by omega)
  obtain ⟨a,b,e⟩ := writes c (deck p) (HeadRom.launch j w) z (signal p j w)
  exact ⟨distance ..,a,b,e,rails ..⟩

theorem actual {p : Book} {c : Bool} {u : Word} {v : Config (machine p c)} {x : Row}
    (h : State u v x) {f : Row → Bool} {m t : Nat} (a : test f m x t=true) :
    State u (iterateSource next v m) (after x t) ∧ f (after x t)=true := by
  induction m generalizing v x t with
  | zero =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [a.1,after,Nat.mul_zero,Ruler.origin]
    exact ⟨h,a.2⟩
  | succ m ih =>
    simp only [test,anyBound,Bool.and_eq_true] at a
    obtain ⟨b,l,e,g⟩ := a
    have z := ih (nextState h e) g
    rw [←plus,Nat.add_sub_of_le l] at z
    exact z

theorem witness {p : Book} {c : Bool} {u : Word}
    (F : Config (machine p c) → Prop) (f : Row → Bool)
    (ok : ∀ {v x},State u v x → (f x=true ↔ F v))
    {v : Config (machine p c)} {x : Row} (h : State u v x)
    {m : Nat} (a : F (iterateSource next v m)) :
    ∃ k t,k≤t ∧ test f k x t=true := by
  induction m generalizing v x with
  | zero => exact ⟨0,0,Nat.le_refl _,(ok h).mpr a⟩
  | succ m ih =>
    by_cases z : halted v
    · rw [iterateSource,show next v=v by rw [next,z]] at a
      exact ih h a
    obtain ⟨d,e⟩ := liveStep h z
    obtain ⟨k,t,l,g⟩ := ih (nextState h e) a
    have pos := positive h e
    refine ⟨k+1,d+t,by omega,?_⟩
    simp only [test,anyBound,Bool.and_eq_true]
    exact ⟨d,by omega,e,by rwa [Nat.add_sub_cancel_left]⟩

theorem observer (p : Book) (r : Word → Bool) (u : Word)
    (F : Config (machine p (r u)) → Prop) (f : Row → Bool)
    (ok : ∀ {v x},State u v x → (f x=true ↔ F v)) :
    Halts next F (initial (machine p (r u)) u) ↔ ∃ t,trial f ((encoding p r).row u) t=true := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,anyBound]
  constructor
  · rintro ⟨m,a⟩
    obtain ⟨k,t,l,g⟩ := witness F f ok (init p r u) a
    exact ⟨32*t,by omega,k,by omega,by rwa [show 32*t/32=t by omega]⟩
  rintro ⟨_,_,m,_,a⟩
  obtain ⟨s,z⟩ := actual (init p r u) a
  exact ⟨m,(ok s).mp z⟩

theorem marked (p : Book) (r : Word → Bool) (u : Word) :
    Halts next (Marked p) (initial (machine p (r u)) u) ↔
      ∃ t,trial markedAt ((encoding p r).row u) t=true :=
  observer p r u _ _ (fun h => (controls h).2.1)

theorem emptyTape (p : Book) (r : Word → Bool) (u : Word) :
    Halts next halted (initial (machine p (r u)) u) ↔
      ∃ t,trial (fun x => x 12) ((encoding p r).row u) t=true :=
  observer p r u _ _ (fun h => (controls h).1)

end Rule30.HeadEmitter
