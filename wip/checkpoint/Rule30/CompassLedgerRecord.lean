import Rule30.CompassLedgerRun

/-! The exact next increase of the blank interval. A comparison
failure preserves the entire stack, including the saved width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Ledger
open CTS (Program)
open Queue (panel)
open Caliper (ray high)
open ForwardTandem (Aligned blank clear)

variable {p : Program} {s t k m : Nat}

theorem strict (p : Program) (s t : Nat) (a : 0<s) (b : 0<t) :
    blank ((panel p).stream t) (ray p s)=true ↔ gap p s<gap p t := by
  obtain ⟨h,_,_⟩ := high p a
  obtain ⟨g,v,u⟩ := high p b
  unfold gap
  rw [clear]
  constructor
  · intro e
    by_cases f : ray p s≤ray p t
    · rw [e _ f g] at v;contradiction
    omega
  intro a i lo hi
  exact u i (by omega) hi

def phase (n : Nat) : Fin 7 := ⟨n%7,Nat.mod_lt _ (by decide)⟩

theorem successor (n : Nat) : inc (phase n)=phase (n+1) := by
  apply Fin.ext
  exact Nat.mod_add_mod n 7 1

theorem smaller (j : Job p) (b : Bool) (z d s n : Nat)
    (h : ∀ u, 0<u → u≤n → gap p (s+u)≤d) :
    walk s (armed j b 0 d z) n=armed j b (phase n) d z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih (by exact fun u g l => h u g (by omega)),advance,
      keep _ _ _ _ _ _ _ (by rw [Nat.add_assoc];exact h _ (by omega) (by omega)),successor]

def ready (j : Job p) (b : Bool) (z s : Nat) := armed j b 0 (gap p s) z

def applyAt (o : Order p) (z t : Nat) := effect o z (gap p t) (t/8)

theorem strike (j : Job p) (b : Bool) (z s t : Nat) (e : 0<t)
    (late : gap p s<gap p (s+t))
    (early : ∀ u, 0<u → u<t → gap p (s+u)≤gap p s) :
    Route s (ready j b z s) (s+t) (applyAt (record j b (phase t)) z (s+t)) := by
  refine ⟨t,rfl,?_⟩
  cases t with
  | zero => omega
  | succ n =>
    rw [ready,walk,smaller j b z (gap p s) s n (fun i a h => early _ a (by omega)),
      advance,Nat.add_assoc s n 1,rise _ _ _ _ _ _ _ late,successor]
    rfl

theorem hop (j : Job p) (b : Bool) (z : Nat) (e : s=2^k*(2*m+1)) :
    Route s (ready j b z s) (s+2^k)
      (applyAt (record j b (phase (2^k))) z (s+2^k)) := by
  have h : 0<s := by rw [e];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have f : Aligned p (panel p).stream ⟨s,ray p s⟩ s :=
    ⟨h,fun _ => rfl,high p h⟩
  apply strike j b z s (2^k) (Nat.two_pow_pos k)
  · exact (strict p s (s+2^k) h (Nat.add_pos_left h _)).mp (f.new e)
  intro u a l
  exact Nat.le_of_not_gt fun v => by
    have q := (strict p s (s+u) h (by omega)).mpr v
    have r : blank ((panel p).stream (s+u)) (ray p s)=false := f.before e u a l
    rw [r] at q;contradiction

end Rule30.Rotor.Front.Pair.Compass.Ledger
