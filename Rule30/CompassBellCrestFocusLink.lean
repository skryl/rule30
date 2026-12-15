import Rule30.CompassBellCrestFocusWire

/-!
Each transfer is causal even on either diagnostic trajectory.
Changing only the sending cell changes the cell immediately
adjacent at the next tick, with the indicated polarity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire

def Linked (x : Row) (i j : Int) := j=i+1 ∨ i=j+1 ∧ x j=false

variable {s : CTS.Config model.prog} {x : Row} {t : Nat} {i j : Int} {v : Bool}

theorem toggles (h : Linked x i j) (v : Bool) :
    Rule30.step (trial x i v) j=Rule30.step x j ↔ v=x i := by
  rcases h with e|⟨e,a⟩
  · rw [Rule30.step,Rule30.step,trial,trial,trial,if_pos (by omega),
      if_neg (by omega),if_neg (by omega),show j-1=i by omega]
    simp [localRule]
  rw [Rule30.step,Rule30.step,trial,trial,trial,if_neg (by omega),if_neg (by omega),
    if_pos (by omega),show j+1=i by omega,a]
  simp [localRule]

theorem edges : ∀ k : Fin 11,∀ b : Bool,∀ z∈Blind.route b k.val,
    k.val=1 ∨ site (k.val+1)=site k.val+1 ∨ (site k.val=site (k.val+1)+1 ∧
      index (k.val+1)<6 ∧ z.testBit (index (k.val+1))=false) := by decide +kernel

theorem linked (p : sim.Rel s x) (v : Bool) (l : t<12) :
    Linked (run (probe x v) t) (site t) (site (t+1)) := by
  by_cases u : t<11
  · obtain ⟨z,m,f⟩ := tracks p v (t:=t) (by omega)
    rcases edges ⟨t,u⟩ _ _ m with a|a|⟨a,h,r⟩
    · change t=1 at a
      rw [a]
      exact .inr ⟨rfl,(turn p v).1⟩
    · exact .inl a
    exact .inr ⟨a,(f _ h).symm.trans r⟩
  rw [show t=11 by omega]
  exact .inl rfl

theorem invert (t : Nat) (v : Bool) : code t (code t v)=v := by
  unfold code
  split <;> simp

theorem injective (t : Nat) (a b : Bool) : code t a=code t b ↔ a=b := by
  exact ⟨fun p => by simpa only [invert] using congrArg (code t) p,congrArg _⟩

theorem transfer (p : sim.Rel s x) (v z : Bool) (l : t<12) :
    read (Rule30.step (set (run (probe x v) t) t z)) (t+1)=z := by
  let y := run (probe x v) t
  have a : read y t=v := stream p v (by omega)
  have b : read (Rule30.step y) (t+1)=v := stream p v (by omega)
  have eq : read (Rule30.step (set y t z)) (t+1)=v ↔ z=v := by
    conv => lhs;rhs;rw [←b]
    rw [read,read,injective,set,toggles (linked p v l),←injective t (code t z),invert]
    change z=read y t ↔ z=v
    rw [a]
  change read (Rule30.step (set y t z)) (t+1)=z
  generalize read (Rule30.step (set y t z)) (t+1)=w at *
  cases w <;> cases v <;> cases z <;> simp_all

theorem original (x : Row) : probe x (!x 4)=x := by
  change trial x 4 (!!x 4)=x
  rw [Bool.not_not,identity]

theorem live (p : sim.Rel s x) (l : t<13) : read (run x t) t=(!x 4) := by
  have a := stream p (!x 4) l
  rwa [original] at a

theorem relay (p : sim.Rel s x) (z : Bool) (l : t<12) :
    read (Rule30.step (set (run x t) t z)) (t+1)=z := by
  have a := transfer p (!x 4) z l
  rwa [original] at a

theorem head (p : sim.Rel s x) (q : s.phase=model.mark) (l : t<13) :
    s.tape.head?=some (read (run x t) t) := by
  rw [live p l]
  exact headNow p q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire
