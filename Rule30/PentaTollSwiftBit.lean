import Rule30.PentaTollSwiftFar

/-! Diagnostic consequence. In a finite splice of two real snapshots
a single distant initial bit can change the open pickup. This does
not assert single-bit sensitivity on the original two histories. -/
namespace Rule30.Penta.Toll.Swift
set_option Elab.async false

def seam (x y : Row) (s : Int) : Row := fun i => if i<s then y i else x i

theorem neighboring (v : Nat → Bool) (n : Nat) (h : v 0≠v n) :
    ∃i,i<n ∧ v i≠v (i+1) := by
  apply Classical.byContradiction
  intro g
  have same (i : Nat) (l : i≤n) : v 0=v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have eq : v i=v (i+1) := Decidable.byContradiction (fun e => g ⟨i,l,e⟩)
      exact (ih (by omega)).trans eq
  exact h (same n (Nat.le_refl _))

theorem oneBit {x y : Row} {t w : Nat}
    (e : ∀i : Int,i<8+↑w → x i=y i)
    (f : run x t 220≠run y t 220) :
    ∃s : Int,8+↑w≤s ∧ s≤220+↑t ∧
      run (seam x y s) t 220≠run (EyeLatch.flip (seam x y s) s) t 220 := by
  let v (k : Nat) := run (seam x y (8+↑w+↑k)) t 220
  have left : v 0=run x t 220 := by
    have h : seam x y (8+↑w+↑(0:Nat))=x := by
      funext i
      rw [seam]
      split
      · exact (e i (by omega)).symm
      rfl
    exact congrArg (fun u => run u t 220) h
  have right : v (221+t)=run y t 220 := by
    unfold v
    apply Decidable.byContradiction
    intro h
    obtain ⟨i,a,g⟩ := EyeLatch.follows h
    have := EyeLatch.bounds g
    exact a (if_pos (by omega))
  obtain ⟨i,_,b⟩ := neighboring v (221+t) (by rw [left,right];exact f)
  let s : Int := 8+↑w+↑i
  change run (seam x y s) t 220≠run (seam x y (8+↑w+↑(i+1:Nat))) t 220 at b
  rw [show (8:Int)+↑w+↑(i+1:Nat)=s+1 by unfold s;omega] at b
  obtain ⟨j,g,p⟩ := EyeLatch.follows b
  have z : j=s := by
    by_cases q : j<s
    · rw [seam,seam,if_pos q,if_pos (by omega)] at g
      contradiction
    apply Int.le_antisymm _ (Int.le_of_not_gt q)
    apply Int.le_of_not_gt
    intro l
    rw [seam,seam,if_neg q,if_neg (by omega)] at g
    contradiction
  rw [z,seam,seam,if_neg (by omega),if_pos (by omega)] at g
  have switched : seam x y (s+1)=EyeLatch.flip (seam x y s) s := by
    funext k
    by_cases h : k=s
    · rw [h,seam,if_pos (by omega),EyeLatch.flip,if_pos rfl,seam,if_neg (by omega)]
      exact (show ∀a b : Bool,a≠b → b=(!a) by decide) _ _ g
    rw [EyeLatch.flip,if_neg h,seam,seam]
    by_cases l : k<s
    · rw [if_pos (by omega),if_pos l]
    rw [if_neg (by omega),if_neg l]
  rw [switched] at b
  have := EyeLatch.bounds p
  exact ⟨s,by unfold s;omega,by omega,b⟩

variable {x : Row} {p : Program} {w a b n : Nat}

theorem Divergence.single (h : Divergence x p w a b n) :
    ∃s : Int,8+↑w≤s ∧ s≤220+↑(length*n-344) ∧
      let y := seam (scene x a) (scene x b) s
      run y (length*n-344) 220≠run (EyeLatch.flip y s) (length*n-344) 220 :=
  oneBit h.agree h.differs

end Rule30.Penta.Toll.Swift
