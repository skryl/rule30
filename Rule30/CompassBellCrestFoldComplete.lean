import Rule30.CompassBellCrestFoldExec

/-!
A mismatch necessarily reaches a finite binary place. Neither
the first unequal pair nor the first unequal place is selected
by the installer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold

def mass : Data → Nat
  | [] => 0
  | p::xs => front p+mass xs

def rounds (xs : Data) := (mass xs).log2+1
def Within (xs : Data) (h : Nat) := ∀p∈xs,p.1<2^h ∧ p.2<2^h

variable {xs : Data} {h n : Nat}

theorem room (xs : Data) : Within xs (rounds xs) := by
  have p : ∀q∈xs,front q≤mass xs := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro q l
      rcases List.mem_cons.mp l with rfl|g
      · rw [mass];omega
      have := ih _ g
      rw [mass];omega
  intro q l
  have z := p q l
  have g : mass xs<2^rounds xs := Nat.lt_log2_self
  unfold front at z;omega

theorem Within.base (e : Within xs 0) : Equal xs := by
  intro p l
  have z := e p l
  rw [Nat.pow_zero] at z
  omega

theorem Within.next (e : Within xs (h+1)) : Within (down xs) h := by
  intro p l
  obtain ⟨q,g,rfl⟩ := List.mem_map.mp l
  have t := e q g
  rw [Nat.pow_succ] at t
  unfold half;dsimp only;omega

theorem apart (e : ¬Tied xs) : ∃k b,Break xs k b := by
  induction xs with
  | nil => exact False.elim (e (by simp [Tied]))
  | cons p xs ih =>
    by_cases q : even p
    · have v : ¬Tied xs := fun g => e (by
        intro z l
        rcases List.mem_cons.mp l with rfl|u
        · exact q
        exact g z u)
      obtain ⟨k,b,l⟩ := ih v
      exact ⟨_,_,.later q l⟩
    exact ⟨_,_,.now q⟩

theorem complete (p : Within xs h) (e : ¬Equal xs) (n : Nat) :
    ∃k b,Found xs n k b := by
  induction h generalizing xs n with
  | zero => exact False.elim (e p.base)
  | succ h ih =>
    by_cases q : Tied xs
    · have z : ¬Equal (down xs) := by
        intro g
        apply e
        intro a v
        have l : a.1/2=a.2/2 := g (half a) (List.mem_map.mpr ⟨_,v,rfl⟩)
        have t := q a v
        unfold even at t;omega
      obtain ⟨_,_,k⟩ := ih p.next z (2*n)
      exact ⟨_,_,.later q k⟩
    obtain ⟨_,_,k⟩ := apart q
    exact ⟨_,_,.now k⟩

theorem accepts (xs : Data) : Halts CTS.next target.marked (initial (seed xs)) ↔ ¬Equal xs := by
  constructor
  · rintro ⟨k,h⟩ g
    exact g.silent _ h
  intro g
  obtain ⟨_,_,e⟩ := complete (room xs) g 1
  exact ⟨_,e.first.2⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
