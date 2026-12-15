import Rule30.CompassDuoTurn

/-!
Move the idle hand out a single unit on the first finish tick.
On the first tick of the second leg compensate by using 191
instead of 192. This creates the duplicate used by the next read.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (large small Lower Raise)

variable {d F V P t : Nat} {a b : Int}

theorem finish (d : Nat) (h : 0<V) (l : 0<F) :
    Path d (stored F V) (4*F+V+7*P) (main (64*↑V)) := by
  let r : Bank := ⟨196*↑F-49,392*↑V,1⟩
  let s : Bank := ⟨0,392*↑V,1⟩
  let u : Bank := ⟨64,392*↑V-392,192⟩
  have i : Path d (stored F V) 1 r := by
    refine .leg ⟨-49,0,1⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,stored,pair,large,small]
      omega
    simp only [r,shift,stored,pair,large,small,Bank.mk.injEq]
    omega
  have j : Path d r (4*F-1) s := by
    refine .leg ⟨-49,0,0⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,r]
      omega
    simp only [r,s,shift,Bank.mk.injEq]
    omega
  have k : Path d s 1 u := by
    refine .leg ⟨64,-392,191⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,s]
      omega
    simp only [s,u,shift,Bank.mk.injEq]
    omega
  have m : Path d u (V-1) (main (64*↑V)) := by
    refine .leg ⟨64,-392,192⟩ (by apply normal <;> decide) ?_ ?_
    · intro k q
      simp only [safe,away,shift,u]
      omega
    simp only [u,main,shift,Bank.mk.injEq]
    omega
  have n : Path d (main (64*↑V)) (7*P) (main (64*↑V)) :=
    still _ (by simp only [safe,away,main];omega)
  exact ((i.trans j (n:=4*F) (by omega)).thenDo (k.trans m (n:=V) (by omega))).thenDo n

theorem raise (d : Nat) (p : 0<P) (m : Nat) (l : 8^m*P≤F)
    (f : Raise P (large F) (small (8^m*P)) t a b) :
    Path d (stored F (8^m*P)) t (pair a b) := by
  induction m generalizing F t with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at f l ⊢
    obtain ⟨rfl,rfl,rfl⟩ := f.unique (.done (Axle.base p (by decide)))
    exact still _ (by simp only [safe,away,stored,pair,large,small];omega)
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at l f ⊢
    have j := Nat.mul_pos (Nat.pow_pos (by decide : 0<8) (n:=m)) p
    cases f with
    | done h => exact False.elim (h (Axle.bigEven ..))
    | more _ h q =>
      obtain ⟨rfl,rfl,rfl⟩ := h.unique (Axle.lift l)
      exact (lift d j l).thenDo (ih (by omega) q)

theorem lower (d : Nat) (p : 0<P) {q : Nat} (h : q%2=1) (m : Nat) (r : 0<V)
    (f : Lower P (large (8^m*(q*P))) (small V) t a) :
    Path d (stored (8^m*(q*P)) V) t (main a) := by
  have j := Nat.mul_pos (show 0<q by omega) p
  induction m generalizing V t with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at f ⊢
    obtain ⟨rfl,rfl⟩ := f.unique (.done (Axle.odd p (by decide) h) (Axle.finish ..))
    exact finish d r j
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 8] at f ⊢
    cases f with
    | done g =>
      apply False.elim
      apply g
      rw [←Nat.mul_assoc (8^m)]
      exact Axle.bigEven ..
    | more _ k u =>
      obtain ⟨rfl,rfl,rfl⟩ := k.unique (Axle.drop ..)
      exact (drop d r (Nat.mul_pos (Nat.pow_pos (by decide)) j)).thenDo (ih (by omega) u)

end Rule30.Rotor.Front.Pair.Compass.Duo
