import Rule30.BobbinLogicBranchNormal

/-! At every finite depth, changing the order of 0 and 3 is possible
under a single chosen first cursor. All other cursors see identity. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (inv)
set_option Elab.async false

variable {n : Nat} {R S : Rel}

theorem ratio (h : Valid n R) (p : Independent n R) (i r s : Digit) :
    ∃w,Quiet w ∧ ∀j,R (sec w j) (normal (j-i+r)++inv n (normal (j-i+s))) := by
  obtain ⟨u,a,e⟩ := row h p (r-i)
  obtain ⟨v,b,f⟩ := row h p (s-i)
  refine ⟨u++inv n v,a.append (b.reverse _),?_⟩
  intro j
  have g (x y z : Digit) : x-y+z=x+(z-y) := by decide +revert
  rw [sec.append a,sec.reverse b,g,g j i s]
  exact h.both (e _) (h.reverse (f _))

theorem refineStep (h : Valid n R) (k : Valid n S) (l : Central R S) (p : Independent n R) :
    Independent n S := by
  intro i
  obtain ⟨u,a,e⟩ := ratio h p i 3 2
  obtain ⟨v,b,f⟩ := ratio h p i 4 0
  refine ⟨comm n u v,a.comm b n,Null.comm a b n,?_,?_⟩
  · rw [sec.comm a b]
    have z := e i
    have y := f i
    rw [(show ∀j : Digit,j-j=0 by decide) i] at z y
    have t : R (sec v i) [0] := by
      refine h.trans y ?_
      simpa only [List.append_assoc] using h.trim (h.erase [0]) [0]
    have r : R (sec u i) ([3]++inv n [0]) := z
    exact k.trans (k.right (l.keep k r t) _) (k.cancel [3] [0])
  intro j ne
  rw [sec.comm a b]
  have d (x y : Digit) : x≠y →
      normal (x-y+3)=normal (x-y+2) ∨ normal (x-y+4)=normal (x-y+0) := by decide +revert
  rcases d j i ne with eq|eq
  · have z := e j
    rw [eq] at z
    exact k.trans (l.keep k (h.trans z (h.erase _)) (h.refl _)) (k.emptyLeft _)
  · have z := f j
    rw [eq] at z
    exact k.trans (l.keep k (h.refl _) (h.trans z (h.erase _))) (k.emptyRight _)

/-- A local commutator can be installed independently at each branch. -/
theorem isolate (n : Nat) : Independent n (Same n) :=
  series n (Independent n) (fun _ => ⟨[],Quiet.empty,Null.empty n,trivial,fun _ _ => trivial⟩)
    (fun _ _ h k l => refineStep h k l)

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
