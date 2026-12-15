import Rule30.TwoSixChainRun

/-!
A single raw NOR launches the shared choice. None of the choice
ports affects any cell to its left on the first tick. All later
branches therefore start from identical lower programs. Replacing
the command alone on any stage redirects its entire remaining bus.
-/
namespace Rule30.Two.Six.Chain
open Ruler
open Rotor (tick)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (aim)

def base (j : Int) : Row := fun k => decide (k=j)

def prepared (j : Int) (v : Bus) (n : Nat) :=
  aim (base j) (load j v n) j 1 (16*n)

def seed (j : Int) (v : Bus) (n : Nat) (a b : Bool) : Row := fun i =>
  if i=j+1 then a else if i=j+2 then b else if i=j+3 then !a else prepared j v n i

def replace (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

variable {x : Row} {j i : Int} {n : Nat} {v : Bus}

theorem support (v : Bus) (a b : Bool) (l : i<j-16*n ∨ j+3<i) : seed j v n a b i=false := by
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),prepared,
    aim.outside _ _ _ _ _ _ (by omega),base,decide_eq_false (by omega)]

theorem independent (v : Bus) (n : Nat) (a b c d : Bool) (l : i≤j) :
    seed j v n a b i=seed j v n c d i := by
  simp [seed,show i≠j+1 by omega,show i≠j+2 by omega,show i≠j+3 by omega]

theorem ports (j : Int) (v : Bus) (n : Nat) (a b : Bool) :
    let x := seed j v n a b
    x j=true ∧ x (j+1)=a ∧ x (j+2)=b ∧ x (j+3)=(!a) := by
  simp [seed,prepared,aim.outside _ _ _ _ _ j (Or.inr (Int.le_refl j)),base, show j≠j+1 by omega,show j≠j+2 by omega,show j≠j+3 by omega]

theorem launch (j : Int) (v : Bus) (n : Nat) (a b : Bool) (g : (a && b)=false) :
    let x := frame (seed j v n a b) 1
    x j=(!(a || b)) ∧ x (j+1)=true := by
  obtain ⟨a0,a1,a2,a3⟩ := ports j v n a b
  dsimp only
  rw [tick,tick,show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,a0,a1,a2,a3]
  cases a <;> cases b <;> first | contradiction | decide

theorem lower (j : Int) (v : Bus) (n : Nat) (a b : Bool) :
    Match (frame (seed j v n a b) 1) (load j v n) j n := by
  intro k l r
  have e (i : Int) (hi : i≤j) : seed j v n a b i=prepared j v n i := by
    rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have eq : frame (seed j v n a b) 1 k=frame (prepared j v n) 1 k := by
    rw [tick,tick,e _ (by omega),e _ (by omega)]
    by_cases p : k+2≤j
    · rw [e _ p]
    rw [show k+1=j by omega,show prepared j v n j=true by
      rw [prepared,aim.outside _ _ _ _ _ _ (by omega),base,decide_eq_true rfl]]
    simp [localRule]
  exact eq.trans (aim.correct _ _ _ _ _ _ (by omega) r)

theorem ready (j : Int) (v : Bus) (n : Nat) (a b : Bool) (g : (a && b)=false) :
    Ready (frame (seed j v n a b) 1) j v n :=
  compiled j v n (lower j v n a b) (launch j v n a b g).2

theorem Ready.redirect (h : Ready x j v n) (b : Bool) : Ready (replace x j b) j v n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨s,u⟩ := h
    have d : Block (replace x j b) (j-16) (v 0) := by
      constructor
      · intro k l
        rw [replace,if_neg (by omega),s.1 _ l]
      rw [replace,if_neg (by omega),s.2]
    have e : ∀ k<j-16, frame (replace x j b) 8 k=frame x 8 k := by
      intro k l
      exact light_cone (fun i lo hi => if_neg (by omega))
    have a : ∀ (y z : Row) (i : Int) (w : Bus) (m : Nat), Ready y i w m → z (i+1)=true →
        (∀ k<i, z k=y k) → Ready z i w m := by
      intro y z i w m
      induction m generalizing y z i w with
      | zero => intros;trivial
      | succ m ih =>
        intro h g eq
        have t : Block z (i-16) (w 0) := by
          refine ⟨?_,by rwa [show i-16+17=i+1 by omega]⟩
          intro k l
          rw [eq _ (by omega),h.1.1 _ l]
        exact ⟨t,ih _ _ _ _ h.2 t.run.2.2 (fun _ l =>
          light_cone (fun i lo hi => eq i (by omega)))⟩
    exact ⟨d,a _ _ _ _ _ u d.run.2.2 e⟩

theorem Ready.other (h : Ready x j v n) (b : Bool) {k : Nat} (l : k<n) :
    read (replace x j b) j k=pick (v k) b := by
  rw [(h.redirect b).selected l,replace,if_pos rfl]

end Rule30.Two.Six.Chain
