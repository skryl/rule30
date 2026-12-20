import Rule30.GridRevisitPhaseStore

/-!
The first m taps distinguish all dot products of the same length
whenever N<2^m≤126N. Each possible m-bit pattern also occurs on
the same taps during the guaranteed waiting interval. Contact is
an orbit event. Locating the taps is a separate external readout.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Bank
open HiddenFollow.Phase
open Ruler (frame)
open Transit.Lag (Assignment)

theorem dotBound (u : Inputs) : dot u≤u.length := by
  induction u with
  | nil => decide
  | cons z u ih =>
    obtain ⟨a,b⟩ := z
    rw [dot,List.length_cons]
    cases (a && b) <;> simp <;> omega

def beat (n k : Nat) := 24*n+34*k

noncomputable def receiver (a : Nat) (u : Inputs) (k i : Nat) :=
  frame (row a u) (beat u.length k) (tap i)

noncomputable def final (a : Nat) (u : Inputs) (i : Nat) :=
  frame (row a u) (duration u) (tap i)

variable {i m n k : Nat} {u : Inputs}

theorem inRange (a : Nat) (l : 2^m≤126*n) (g : i<m) : lower a n≤tap i := by
  have h : 2^i≤2^m := Nat.pow_le_pow_right (by decide) (by omega)
  have z := bound i
  unfold lower;omega

theorem read (a : Nat) (l : 2^m≤126*u.length) (g : i<m) (e : k≤2^m) :
    receiver a u k i=bank (a+3*u.length+k) i := by
  have b := dotBound u
  have y : beat u.length k≤duration u := by unfold beat duration;omega
  have z := during a u y _ (inRange a l g) (west i)
  rw [show 34*a+78*u.length+beat u.length k=34*(a+3*u.length+k) by unfold beat;omega] at z
  exact z

theorem words (a : Nat) (l : 2^m≤126*u.length) (data : Nat → Bool) :
    ∃k,k<2^m ∧ ∀i,i<m → receiver a u k i=data i := by
  obtain ⟨k,b,z⟩ := Transit.Lag.assign (digital (a+3*u.length)) m data
  refine ⟨k,b,fun i q => ?_⟩
  rw [read a l q (by omega)]
  simpa using z 0 i q

theorem nonlinear (a : Nat) (l : 2^m≤126*u.length)
    {i j : Nat} (q : i<j) (r : j<n) (e : n<m) :
    ∃ aux b c z, ∀ s t tail, ∃ k, k<2^m ∧
      Assignment (receiver a u) i j n aux b c z s t tail m k := by
  obtain ⟨aux,b,c,z,g⟩ := Transit.Lag.operation (digital (a+3*u.length)) q r
  refine ⟨aux,b,c,z,fun s t tail => ?_⟩
  obtain ⟨k,d,f⟩ := g s t tail m e
  have h := f 0
  rw [Nat.mul_zero,Nat.add_zero] at h
  refine ⟨k,d,?_,?_,?_⟩
  · intro w lo
    rw [read a l (by omega : w<m) (by omega)]
    exact h.1 w lo
  · intro w lo hi
    rw [read a l hi (by omega)]
    exact h.2.1 w lo hi
  rw [read a l e (by omega)]
  exact h.2.2

theorem terminal (a : Nat) (l : 2^m≤126*u.length) (g : i<m) :
    final a u i=bank (sum a u) i := (contact a u).2 _ (inRange a l g) (west i)

private theorem residue (a b p : Nat) (l : a<b) (h : b<a+p) : a%p≠b%p := by
  intro z
  have x := Nat.mod_add_div a p
  have y := Nat.mod_add_div b p
  have q : a/p<b/p := by
    apply Nat.lt_of_not_le
    intro v
    have := Nat.mul_le_mul_left p v
    omega
  have u := Nat.mul_le_mul_left p (show a/p+1≤b/p by omega)
  rw [Nat.mul_succ] at u
  omega

theorem exactCount (a : Nat) (u v : Inputs) (h : u.length=v.length)
    (q : u.length<2^m) (l : 2^m≤126*u.length) :
    (∀i,i<m → final a u i=final a v i) ↔ dot u=dot v := by
  have z (i : Nat) (g : i<m) := terminal (u:=v) a (m:=m) (by omega) g
  have b := dotBound u
  have c := dotBound v
  constructor
  · intro g
    have e : ∀i,i<m → bank (0+sum a u) i=bank (0+sum a v) i := by
      intro i d
      rw [Nat.zero_add,Nat.zero_add,←terminal a l d,←z i d]
      exact g i d
    have r := ((digital 0).prefix_mod _ _ _).mp e
    unfold sum at r
    by_cases f : dot u<dot v
    · exact False.elim (residue _ _ _ (by omega) (by omega) r.symm)
    by_cases f : dot v<dot u
    · exact False.elim (residue _ _ _ (by omega) (by omega) r)
    omega
  intro g i d
  rw [terminal a l d,z i d,sum,sum,h,g]

end Rule30.Grid.Revisit.PhaseCounter.Bank
