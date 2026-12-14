import Rule30.CompassQueueEchoRead

/-!
Move a second launch head to the survivor repeatedly, leaving the
original survivor bookmarked. At the first empty reading keep two
candidate heads. The separation of those heads is exactly the time
for one unit of any append.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Echo
open CTS (Program)
open Pulse (Word)

inductive Tail (L : Trace) : Nat → Nat → Nat → Prop
  | stop {s z} : Read L s none z → Tail L s z.one z.two
  | more {s z b l r} : Read L s (some b) z → Tail L (z.win b) l r → Tail L s l r

variable {L : Trace} {s j l r : Nat} {p : Program} {w : Word}

theorem Launch.endpoints (h : Launch p L s j w) :
    ∃ l, Tail L s l (l+2^(limit j w+1)) := by
  induction w generalizing s j with
  | nil =>
    have e := Tail.stop (show Read L s none (expected s j) from h.read)
    refine ⟨(expected s j).one,?_⟩
    rw [show (expected s j).one+2^(limit j []+1)=(expected s j).two by
      simp [expected,limit,Nat.pow_succ];omega]
    exact e
  | cons b w ih =>
    obtain ⟨u,g⟩ := ih h.survivor
    rw [consLimit]
    exact ⟨u,.more (b:=b) h.read g⟩

theorem Launch.separation (h : Launch p L s j w) (g : Tail L s l r) :
    r=l+2^(limit j w+1) := by
  induction w generalizing s j with
  | nil =>
    cases g with
    | stop a =>
      obtain ⟨_,rfl⟩ := h.exact.mp a
      simp [expected,limit,Nat.pow_succ]
      omega
    | more a =>
      have := (h.exact.mp a).1
      contradiction
  | cons b w ih =>
    cases g with
    | stop a =>
      have := (h.exact.mp a).1
      contradiction
    | more a g =>
      obtain ⟨v,rfl⟩ := h.exact.mp a
      obtain rfl := Option.some.inj v
      rw [consLimit]
      exact ih h.survivor g

/-- Start a pointer at l and another at u. Step both together until
the first coincides with the bookmark r. Return the second pointer. -/
inductive Walk (r : Nat) : Nat → Nat → Nat → Prop
  | meet {u} : Walk r r u u
  | tick {l u v} : l≠r → Walk r (l+1) (u+1) v → Walk r l u v

inductive Copies (l r : Nat) : Nat → Nat → Nat → Prop
  | zero {u} : Copies l r 0 u u
  | more {u v w m} : Walk r l u v → Copies l r m v w → Copies l r (m+1) u w

theorem Walk.span {u v : Nat} (g : Walk r l u v) : v+l=u+r := by
  induction g <;> omega

theorem Walk.run (l u n : Nat) : Walk (l+n) l u (u+n) := by
  induction n generalizing l u with
  | zero => simpa using (Walk.meet (r:=l) (u:=u))
  | succ n ih =>
    apply Walk.tick (by omega)
    rw [show l+(n+1)=l+1+n by omega,show u+(n+1)=u+1+n by omega]
    exact ih _ _

theorem Copies.exact (l n m u v : Nat) : Copies l (l+n) m u v ↔ v=u+n*m := by
  induction m generalizing u with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    constructor
    · intro h;cases h;rfl
    rintro rfl
    exact .zero
  | succ m ih =>
    rw [Nat.mul_succ,show u+(n*m+n)=u+n+n*m by omega]
    constructor
    · intro g
      cases g with
      | more a z =>
        have w := a.span
        have e := (ih _).mp z
        omega
    exact fun h => .more (Walk.run l u n) ((ih _).mpr h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Echo
