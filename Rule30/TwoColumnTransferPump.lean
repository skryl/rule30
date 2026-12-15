import Rule30.TwoColumnTransferLift

/-!
If a unit-transfer path returns to the same control label on the
same axis with more units, without both registers ever emptying,
then it cannot be a first-halt prefix.
-/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

variable {v : State m} {z : Label m}

theorem pump (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (x : 0<s.x) (y : s.y=0) (e : 0<n) (w : warm p s n)
    (f : stateAt p s n=Height.up s b) (d : Nat) (l : First.atStep p (Height.up s d) h) :
    False := by
  induction h using Nat.strongRecOn generalizing d with
  | ind h ih =>
    have g : linked p q r s (Height.up s d) d := Or.inl ⟨⟨x,Or.inl y⟩,rfl⟩
    obtain ⟨k,t,v⟩ := lift_run a c g w
    have z := before l (n:=k) (by
      unfold stopped
      rw [v.pc]
      exact (w n (Nat.le_refl _)).1)
    have r := Height.drop l (i:=k) (by omega)
    rw [f] at v
    rcases v with ⟨_,f⟩|⟨⟨p0,_⟩,_⟩
    · apply ih (h-k) (by omega) (b+d)
      rw [f,show Height.up (Height.up s b) d=Height.up s (b+d) by
        simp [Height.up,Nat.add_assoc]] at r
      exact r
    change 0<s.y at p0
    omega

def mass (s : State m) := s.x+s.y

def event (p : Table m) (s : State m) (n i k : Nat) :=
  i≤n ∧ mass (stateAt p s i)=k ∧
    ∀ t, i<t → t≤n → k<mass (stateAt p s t)

theorem event.lt {l : Nat} (u : event p s n i k) (v : event p s n j l)
    (w : k<l) : i<j := by
  rcases Nat.lt_trichotomy i j with g|g|g
  · exact g
  · rw [g] at u
    have := u.2.1.symm.trans v.2.1
    omega
  have := v.2.2 i g u.1
  rw [u.2.1] at this
  omega

theorem event.shrink {l : Nat} (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (u : First.atStep p s h) (w : 0<k) (v : k<l)
    (x : event p s n i k) (y : event p s n j l) (t : j<h)
    (b1 : (stateAt p s i).y=0) (b2 : (stateAt p s j).y=0)
    (g : (stateAt p s i).pc=(stateAt p s j).pc) : False := by
  have k0 := x.2.1
  have l0 := y.2.1
  unfold mass at k0 l0
  have d := x.lt y v
  have r : warm p (stateAt p s i) (j-i) := by
    intro t' f
    rw [← Height.add]
    refine ⟨u.2 _ (by omega),?_⟩
    by_cases z : t'=0
    · rw [z,Nat.add_zero];omega
    have := x.2.2 (i+t') (by omega) (by have := y.1;omega)
    unfold mass at this
    omega
  have f : stateAt p (stateAt p s i) (j-i)=Height.up (stateAt p s i) (l-k) := by
    rw [← Height.add,Nat.add_sub_of_le (Nat.le_of_lt d)]
    rw [Height.up,g,b1,show (stateAt p s i).x+(l-k)=(stateAt p s j).x by omega,← b2]
  apply pump a c (by omega) b1 (by omega : 0<j-i) r f 0 (h:=h-i)
  simp only [Height.up,Nat.add_zero]
  exact Height.drop u (by omega)

theorem event.flip (g : event p s n i k) : event (swapped p) (exchange s) n i k := by
  unfold event mass
  simp only [Route.swapped_run]
  simpa only [event,mass,exchange,Nat.add_comm] using g

end Rule30.Two.Column.Path.Transfer
