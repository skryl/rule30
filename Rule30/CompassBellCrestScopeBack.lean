import Rule30.CompassBellCrestScopeUndo

/-!
A failed synchronization check asks for a wider window. Success
certifies all retained bits even if the true alternating tail
starts beyond the observed data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope

def Sync (x : Row) (j : Int) :=
  x (j+2)= !x (j+1) ∧ x (j+3)=x (j+1) ∧
  x (j+4)= !x (j+1) ∧ x (j+5)=x (j+1)

instance (x : Row) (j : Int) : Decidable (Sync x j) := by unfold Sync;infer_instance

def back (x : Row) (R : Nat) : Nat → Option Row
  | 0 => some x
  | n+1 =>
    let j := R-5
    if 5≤R ∧ Sync x j then back (lookup (buffer x R)) j n else none

variable {x y z : Row} {R n : Nat} {i : Int}

theorem Match.trans (a : Match x y i) (b : Match y z i) : Match x z i :=
  fun j l u => (a j l u).trans (b j l u)

theorem syncOf (m : Match x y (i+5)) (p : 0≤i) (a : Alt y (i+1)) : Sync x i := by
  have b (k : Int) (l : 1≤k) (v : k≤4) : x (i+(k+1))= !x (i+k) := by
    rw [m _ (by omega) (by omega),m _ (by omega) (by omega),←Int.add_assoc]
    exact a _ (by omega)
  have b1 : x (i+2)= !x (i+1) := b 1 (by decide) (by decide)
  have b2 : x (i+3)= !x (i+2) := b 2 (by decide) (by decide)
  have b3 : x (i+4)= !x (i+3) := b 3 (by decide) (by decide)
  have b4 : x (i+5)= !x (i+4) := b 4 (by decide) (by decide)
  rw [b1,Bool.not_not] at b2
  rw [b2] at b3
  rw [b3,Bool.not_not] at b4
  exact ⟨b1,b2,b3,b4⟩

theorem reduced (m : Match x (step y) R) (e : 5≤R ∧ Sync x ↑(R-5:Nat)) :
    Match (inverse x R) y ↑(R-5:Nat) := by
  let j : Int := ↑(R-5:Nat)
  have p := e.1
  have t := (actual x R).swap.trans m
  rw [show (R:Int)=j+5 by unfold j;omega] at t
  apply peel t (by unfold j;omega)
  all_goals
    have g := (actual x R).swap
    rw [g _ (by unfold j;omega) (by unfold j;omega),g _ (by unfold j;omega) (by unfold j;omega)]
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2.1
  · exact e.2.2.2.2

theorem backSound (m : Match x (run y n) R) (h : back x R n=some z) :
    Match z y ↑(R-5*n:Nat) := by
  induction n generalizing x R with
  | zero =>
    rw [back,Option.some.injEq] at h
    subst z;simpa using m
  | succ n ih =>
    rw [back] at h
    split at h
    · rename_i e
      rw [show R-5*(n+1)=R-5-5*n by omega]
      exact ih (reduced (y:=run y n) m e) h
    contradiction

theorem backComplete (m : Match x (run y n) R) (a : Alt y i)
    (l : 5*n≤R) (u : i+5*↑n≤↑R) : ∃ z,back x R n=some z := by
  induction n generalizing x R with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    have h : 5≤R ∧ Sync x ↑(R-5:Nat) := by
      refine ⟨by omega,syncOf (y:=run y (n+1)) ?_ (by omega) ?_⟩
      · rw [show ↑(R-5:Nat)+(5:Int)=↑R by omega];exact m
      intro j r
      exact a.after _ _ (by omega)
    rw [back,if_pos h]
    exact ih (reduced (y:=run y n) m h) (by omega) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
