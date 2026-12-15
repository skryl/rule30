import Rule30.ForwardLoomGlassPatch

/-! A finite prefix of local outputs uses a periodic western
tail. The entire construction takes the rule and the requested
length, with no access to the initial word. -/
namespace Rule30.ForwardLoom.Glass.Deck
open Rotor.Front.Pair.Compass.Queue.Flare (Base)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
variable {r : Nat} (q : Deck r) (f : Rule)

def stack : Nat → Deck r
  | 0 => q
  | n+1 => (stack n).push f n

theorem step (n : Nat) :
    Covers (q.stack f (n+1)).c (q.stack f n).c (slot (q.stack f n).c n+1) :=
  (q.stack f n).cover f n

theorem header (n : Nat) : Covers (q.stack f n).c q.c q.c.d := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,by intros;rfl⟩
  | succ n ih =>
    apply (q.step f n).trans ih
    have := bound (q.stack f n).c n
    rw [ih.d] at this
    omega

theorem limit (n : Nat) :
    Base (q.stack f (n+1)).c.x (slot (q.stack f (n+1)).c n-2) 47 := by
  rw [stack,(q.stack f n).stays f n]
  exact base f (q.stack f n).c n

theorem all (n i : Nat) (l : i<n) : Ready f (q.stack f n).c i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : i=n
    · subst i
      exact (q.stack f n).ready f n
    have h := below (q.stack f n).c (show i<n by omega)
    exact (q.step f n).ready (by omega) (ih (by omega))

theorem anchored (i n : Nat) (l : i<n) :
    Covers (q.stack f n).c (q.stack f (i+1)).c (slot (q.stack f (i+1)).c i-2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : i=n
    · subst i
      exact ⟨rfl,rfl,rfl,by intros;rfl⟩
    have h := ih (by omega)
    have g := below (q.stack f n).c (show i<n by omega)
    rw [h.point (j:=i) (by omega)] at g
    exact (q.step f n).trans h (by omega)

theorem descent (i : Nat) : slot (q.stack f i).c i+1≤q.c.d-↑i := by
  have h := bound (q.stack f i).c i
  rwa [(q.header f i).d] at h

theorem stable (n m : Nat) (i : Int) (l : q.c.d-↑n≤i) (h : n≤m) :
    (q.stack f m).c.x i=(q.stack f n).c.x i := by
  induction m with
  | zero =>
    rw [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    have := q.descent f m
    rw [(q.step f m).x _ (by omega),ih (by omega)]

end Rule30.ForwardLoom.Glass.Deck
