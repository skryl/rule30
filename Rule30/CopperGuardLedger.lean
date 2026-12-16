import Rule30.CopperGuardWindowCount

/-!
A live queue before the marker consists of the initial word and
some ordinary appended packets with a prefix deleted. That shape
alone forbids the dyadic count, without decoding the source.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (launch limit)
open Plan (Target)
open CTS (initial next)
open Siren (plain after add)

def Booked (a : Word) (m : Nat) (u : Word) :=
  ∃ h v, h.length=m ∧ h++u=a++encode v

theorem coupled (u v : Word) : encode (u++v)=encode u++encode v := by
  simp only [encode,plain,List.map_append,join]

theorem single (b : Bool) : encode [b]=letter (some b) := rfl

theorem unmarked (a : Word) (m : Nat) (u : Word) (e : Booked a m u) :
    ¬Seen (launch 0 a) (launch (3*m) u) := by
  obtain ⟨h,v,rfl,r⟩ := e
  rw [←List.reverse_reverse v] at r
  cases j : v.reverse with
  | nil =>
    rw [j] at r
    change h++u=a++[] at r
    rw [List.append_nil] at r
    rw [←r]
    exact delete h u
  | cons b v =>
    rw [j,List.reverse_cons,coupled,single,←List.append_assoc] at r
    have x : launch 0 a≤2^(3*(a++encode v.reverse).length) := by
      have g := (Queue.range 0 a).2
      rw [limit,Nat.zero_add] at g
      apply Nat.le_trans g
      exact Nat.pow_le_pow_right (by decide) (by simp;omega)
    rcases List.append_eq_append_iff.mp r with ⟨z,f,rfl⟩|⟨z,rfl,f⟩
    · rw [f,List.length_append,show 3*(h.length+z.length)=limit (3*h.length) z by
        unfold limit;omega] at x
      exact whole _ _ _ x
    have g := congrArg List.length f
    rw [List.length_append,show (letter (some b)).length=4 from rfl] at g
    have e := residual _ b z.length (by omega) x
    rw [f,List.drop_left] at e
    rw [List.length_append,Nat.mul_add]
    exact e

def Live (p : Target) (w : Word) (m : Nat) :=
  ∀ i<m, (after (start p w) i).tape≠[]

theorem accounted (p : Target) (w : Word) (m : Nat) (g : Live p w m)
    (h : ¬Has (after (start p w) m).tape none) :
    Booked (encode w) m (after (start p w) m).tape := by
  induction m with
  | zero => exact ⟨[],[],rfl,(List.append_nil _).symm⟩
  | succ m ih =>
    have a : ¬Has (after (start p w) m).tape none := by
      intro e
      obtain ⟨i,k,f⟩ := (onset ..).mp e
      exact h ((onset ..).mpr ⟨i,by omega,f⟩)
    obtain ⟨r,v,l,f⟩ := ih (fun i t => g i (by omega)) a
    have n := g m (by omega)
    rw [add] at h ⊢
    cases z : after (start p w) m with
    | mk i u =>
      rw [z] at f h n
      cases u with
      | nil => exact False.elim (n rfl)
      | cons b s =>
        change r++(b::s)=_ at f
        rcases outputs p i b with e|⟨t,e⟩
        · exact False.elim (h (suffix p ⟨i,b::s⟩ e))
        have d : (after (CTS.Config.mk (p:=(target p).prog) i (b::s)) 1).tape=s++encode t := by
          rw [←e]
          change (if b then s++(target p).prog.rules i else s)=_
          cases b <;> simp
        rw [d]
        refine ⟨r++[b],v++t,by simp [l],?_⟩
        rw [coupled,←List.append_assoc (encode w),←f,←List.append_assoc,
          List.append_assoc r [b] s,List.cons_append,List.nil_append]

theorem quiet (p : Target) (w : Word) (m : Nat) (g : Live p w m)
    (h : ¬Has (after (start p w) m).tape none) :
    ¬Seen (launch 0 (encode w)) (launch (3*m) (after (start p w) m).tape) :=
  unmarked _ _ _ (accounted _ _ _ g h)

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
