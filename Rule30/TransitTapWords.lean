import Rule30.TransitOpportunity

/-!
Every doubling pattern passing the open-bit test is realized by a
controlled action of zero clock residue. A starting tape can be
specified in advance.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes

def act0 (a : Tape) : Transform := mask id a

theorem tri0 (a : Tape) : Unitriangular (act0 a) :=
  mask_tri (show Unitriangular id from fun _ _ _ _ => rfl) _

theorem row0 (a : Tape) (n : Nat) : toggle (act0 a) n = row a n := by
  funext x
  exact (show ∀ a b : Bool, ((a ^^ b) ^^ a) = b by decide) _ _

theorem flat0 (a : Tape) (m : Nat) : Flat m (act0 a) := by
  intro n _
  rw [row0]
  exact row_ok a n

variable {n m : Nat} {a b x : Tape} {f g : Transform}

theorem Same.taps (h : Same n f g) (u : Unitriangular f) (x : Tape) :
    Agree n (Lift.tap f x) (Lift.tap g x) := fun _ hi => h.tap u x hi

theorem Same.total (h : Same n f g) (u : Unitriangular f) (x : Tape)
    {c : Test} (s : Small n c) : Lift.total f x n c = Lift.total g x n c := by
  rw [Lift.total,Lift.total,h.period u x (Nat.le_refl n)]
  exact accum_eq (fun i _ => s _ _ (h.iter u x i))

theorem truncate (e : Agree (offset n) a b) : Same n (act0 a) (act0 b) :=
  (mask_same id).mpr e

theorem append_same (n : Nat) (a c : Tape) :
    Same n (act0 (join (offset n) a c)) (act0 a) :=
  truncate (head _ _ _)

theorem append_tap (n : Nat) (x a c : Tape) :
    tap (act0 (join (offset n) a c)) x n = total (act0 a) x n (decode n c) := by
  rw [← total_toggle,row0,row,tail]
  exact (append_same n a c).total (tri0 _) x (legal n c).small

theorem choose_mask (e : Agree n (tap (act0 a) x) b) (h : Fits (n+1) b) :
    ∃ c, total (act0 a) x n (decode n c) = b n := by
  cases d : b n with
  | false =>
    obtain ⟨c,v⟩ := onto (zero n)
    exact ⟨c,by rw [v,total_zero]⟩
  | true =>
    have z : openBit (tap (act0 a) x) n = true := by
      rw [openBit_same e]
      cases p : openBit b n with
      | true => rfl
      | false => rw [h _ (by omega) p] at d;contradiction
    obtain ⟨f,s,u⟩ := (can_iff (tri0 a) x n).mpr z
    obtain ⟨c,v⟩ := onto s
    exact ⟨c,by rw [v,u]⟩

theorem code (x : Tape) (h : Fits m b) : ∃ a, Agree m (tap (act0 a) x) b := by
  induction m with
  | zero => exact ⟨x,fun _ lt => by omega⟩
  | succ m ih =>
    obtain ⟨a,e⟩ := ih (fun i lt => h i (by omega))
    obtain ⟨c,v⟩ := choose_mask e h
    refine ⟨join (offset m) a c,fun i lt => ?_⟩
    by_cases eq : i=m
    · subst i;rw [append_tap,v]
    exact ((append_same m a c).tap (tri0 _) x (by omega)).trans (e i (by omega))

theorem fits_same (e : Agree m a b) (h : Fits m a) : Fits m b := by
  intro n lt q
  have lo : Agree n a b := fun i t => e i (by omega)
  rw [← openBit_same lo] at q
  rw [← e n lt]
  exact h n lt q

theorem exact_taps (b x : Tape) (m : Nat) :
    Fits m b ↔ ∃ w : Transit.Word, w.length % 2^m = 0 ∧ Agree m (tap (scan w) x) b := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := code x h
    obtain ⟨w,t,u⟩ := (classification (tri0 a)).mp ((flat_iff (tri0 a)).mp (flat0 a m))
    rw [Nat.zero_mod] at t
    exact ⟨w,t,fun i lt => (Same.tap u (packet _) x lt).trans (e i lt)⟩
  rintro ⟨w,t,e⟩
  have z : Signature m 0 (scan w) := by
    apply (classification (packet _)).mpr
    exact ⟨w,by rwa [Nat.zero_mod],fun _ _ _ => rfl⟩
  exact fits_same e (fits (packet _) ((flat_iff (packet _)).mpr z) x)

end Rule30.Controlled.Exact.Lift
