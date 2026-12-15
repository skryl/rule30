import Rule30.DoubleRelayFoldSim

/-!
The terminal bit for X initially zero is the Thue–Morse bit of
Y. In particular the accepted unary language has no eventual period.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape flow low)

def tm (n : Nat) : Bool :=
  if h : n=0 then false else mix (low n) (tm (n/2))
termination_by n
decreasing_by omega

def answer (a y : Nat) := mix (tm (a+y/4)) (mix (low (y/2)) (low y))

theorem assoc (a b c : Bool) : mix (mix a b) c=mix a (mix b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem commute (a b : Bool) : mix a b=mix b a := by cases a <;> cases b <;> rfl
theorem complement (a b : Bool) : mix a (!b)=(!mix a b) := by cases a <;> rfl

theorem digit (n : Nat) : tm n=mix (low n) (tm (n/2)) := by
  by_cases h : n=0
  · rw [h];rfl
  rw [tm,dif_neg h]

theorem even (n : Nat) : tm (2*n)=tm n := by
  rw [digit,show low (2*n)=false from decide_eq_false (by omega),show 2*n/2=n by omega];rfl

theorem odd (n : Nat) : tm (2*n+1)=(!tm n) := by
  rw [digit,show low (2*n+1)=true from decide_eq_true (by omega),show (2*n+1)/2=n by omega];rfl

theorem initial (y : Nat) : answer 0 y=tm y := by
  rw [answer,Nat.zero_add,show y/4=y/2/2 by omega,commute,commute (low (y/2)),assoc,
    ←digit,←digit]

theorem aperiodic (b p : Nat) (pos : 0<p) : ¬∀ n≥b,tm (n+p)=tm n := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro e
    by_cases h : p%2=0
    · apply ih (p/2) (by omega) (by omega)
      intro n l
      have a := e (2*n) (by omega)
      rwa [show 2*n+p=2*(n+p/2) by omega,even,even] at a
    have same (n : Nat) (l : b≤n) : tm (n+p/2)=tm (n+p/2+1) := by
      have u := e (2*n) (by omega)
      have v := e (2*n+1) (by omega)
      rw [show 2*n+p=2*(n+p/2)+1 by omega,odd,even] at u
      rw [show 2*n+1+p=2*(n+p/2+1) by omega,even,odd] at v
      rw [v,←u,Bool.not_not]
    have g := same (2*b+p/2) (by omega)
    rw [show 2*b+p/2+p/2=2*(b+p/2) by omega,odd,even] at g
    cases t : tm (b+p/2) <;> rw [t] at g <;> contradiction

theorem steady (ds : Tape) (e : ∀ r,flow ds r=r) (n : Nat) (rs : Tape) (q : Bool) :
    flow (copies ds n rs) q=flow rs q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,joined,e,ih]

theorem unitBit (q : Bool) : flow unit q=q := by cases q <;> rfl
theorem backBit (q : Bool) : flow back q=q := by cases q <;> rfl
theorem tailBit (b q : Bool) : flow (tail b) q=mix b q := by cases b <;> cases q <;> rfl

theorem through (n : Nat) (b : Bool) (rs : Tape) (q : Bool) :
    flow (slice n b rs) q=flow rs (mix b q) := by
  rw [slice,steady unit unitBit,joined,tailBit]

theorem carries (n : Nat) (q : Bool) : flow (levels n) q=mix (tm n) q := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    by_cases h : n=0
    · rw [h,zero,tm,dif_pos rfl];cases q <;> rfl
    rw [positive n (by omega),steady back backBit,front,through,ih _ (by omega),←assoc,
      commute (tm (n/2)),←digit]

theorem output (a y : Nat) : flow (Part.opening a y).tape (low y)=answer a y := by
  rw [Part.opening,Part.tape,through,carries];rfl

end Rule30.Two.Feedback.Five.Watch.Fold
