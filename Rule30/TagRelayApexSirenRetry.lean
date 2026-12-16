import Rule30.TagRelayApexSirenDrop

/-! A fixed station sees exactly the unlost transmissions, including
when arbitrarily many actual 0110 packets have been damaged in flight.
No time, phase or erasure input enters the station. -/
namespace Rule30.TagRelay.Apex.Siren.Drop
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Fixed (signature tone)
open Rule30.Packet (Has)

variable {x : Row} {e : Faults} {i : Nibble} {n t : Nat}

def test (dense : Bool) (v : Nat → Row) (t : Nat) :=
  ∀j,j<Beacon.width false → Beacon.needed false dense j →
    v (t+j) sensor=Beacon.word j

theorem clean_test (dense : Bool) (x : Row) (t : Nat) :
    test dense (trial x clean) t ↔ Beacon.found false dense x t := by
  simp only [test,unedited,Beacon.found]

theorem high (g : Prepared x i) (e : Faults) (n : Nat) :
    trial x e (visit*n+2115) sensor=true ↔ position i n=5 ∧ e n=false := by
  rw [column g e n (by decide),profile]
  have a : Loss.missed 2115=false := by decide +kernel
  have b : Fixed.baseline 2115=false := by decide +kernel
  by_cases p : position i n=5 <;> cases h : e n <;> simp [p,a,tone,b]

private theorem blank (g : Prepared x i) (e : Faults) (n : Nat)
    (j : Nat) (l : 22≤j) (r : j≤422) : trial x e (visit*n+j) sensor=false := by
  rw [before _ _ _ (by omega)]
  have q := (Beacon.frame (boundary g e n) regular 0).blank
  rw [Stream.clock,run] at q
  exact q j l r

private theorem front (g : Prepared x i) (e : Faults) (n t : Nat) (dense : Bool)
    (h : test dense (trial x e) (visit*n+t)) (u : t+6≤14284) :
    signature (profile (position i n) (e n)) t=true := by
  have a (j : Nat) (l : j≤6) : profile (position i n) (e n) (t+j)=Beacon.word j := by
    have w := h j (by change j<3286;omega) (Or.inr (Or.inl l))
    rwa [Nat.add_assoc,column g e n (by omega)] at w
  have z : profile (position i n) (e n) t=Beacon.word 0 := a 0 (by decide)
  rw [signature,z,a 1 (by decide),a 2 (by decide),a 3 (by decide),
    a 4 (by decide),a 5 (by decide),a 6 (by decide)]
  decide +kernel

theorem within (g : Prepared x i) (e : Faults) (dense : Bool) (n t : Nat) (l : t<visit) :
    test dense (trial x e) (visit*n+t) ↔
      position i n=5 ∧ e n=false ∧ t=2109 := by
  constructor
  · intro h
    by_cases u : t+6≤14284
    · have c := front g e n t dense h u
      unfold profile at c
      by_cases p : position i n=5 ∧ e n=true
      · simp only [if_pos p] at c
        exact False.elim (Loss.absent _ c)
      simp only [if_neg p] at c
      obtain ⟨m,d⟩ := (Fixed.unique _ _).mp c
      exact ⟨m,by cases a : e n; rfl; exact False.elim (p ⟨m,a⟩),d⟩
    have a : visit=17380 := rfl
    obtain ⟨j,b,c,d⟩ := Beacon.cover false (visit-t) (by omega)
      (by change _≤3263;omega)
    have m := Beacon.high false j b
    have p := (h j m.1 (Or.inr (Or.inr b))).trans m.2
    rw [show visit*n+t+j=visit*(n+1)+(t+j-visit) by rw [Nat.mul_succ];omega,
      blank g e _ _ (by omega) (by omega)] at p
    contradiction
  rintro ⟨a,b,rfl⟩ j p _
  change j<3286 at p
  rw [Nat.add_assoc,column g e n (by omega),profile,a,b,if_neg (by simp)]
  rfl

theorem detected (g : Prepared x i) (e : Faults) (dense : Bool) (t : Nat) :
    test dense (trial x e) t ↔
      ∃n,t=visit*n+2109 ∧ position i n=5 ∧ e n=false := by
  constructor
  · intro h
    have b := Nat.div_add_mod t visit
    have a := (within g e dense (t/visit) (t%visit)
      (Nat.mod_lt _ (by decide))).mp (by rwa [b])
    rw [a.2.2] at b
    exact ⟨_,b.symm,a.1,a.2.1⟩
  rintro ⟨n,rfl,a,b⟩
  exact (within g e dense n 2109 (by decide)).mpr ⟨a,b,rfl⟩

theorem delivered (g : Prepared x start) (e : Faults) (dense : Bool) (t : Nat) :
    test dense (trial x e) t ↔ ∃n,t=visit*n+2109 ∧ 3≤n ∧ e n=false := by
  rw [detected g]
  simp only [onset]

theorem rejects (g : Prepared x i) (p : i∈[ordinary,pause,zero,empty])
    (e : Faults) (dense : Bool) (t : Nat) : ¬test dense (trial x e) t := by
  rintro a
  obtain ⟨n,_,u,_⟩ := (detected g e dense t).mp a
  exact quiet i p n u

/-- An arbitrary finite loss burst, begun before or during transmission,
can be followed by a genuine later 0110 and a successful detection. -/
theorem retry (g : Prepared x start) (e : Faults) (dense : Bool)
    (u : 3≤n) (h : e n=false) :
    Has (generated x e n) (-877) 4 6 ∧
    Has (trial x e (visit*n+2066)) (-877) 4 6 ∧
    test dense (trial x e) (visit*n+2109) := by
  have p := (onset n).mpr u
  have a := emission g e n
  have b := received g e n
  rw [if_pos p] at a
  rw [if_pos p,h,if_neg (by decide)] at b
  exact ⟨a,b,(within g e dense n _ (by decide)).mpr ⟨p,h,rfl⟩⟩

theorem lost (g : Prepared x start) (e : Faults) (dense : Bool)
    (u : 3≤n) (h : e n=true) :
    Has (generated x e n) (-877) 4 6 ∧
    Has (trial x e (visit*n+2066)) (-877) 4 4 ∧
    ¬test dense (trial x e) (visit*n+2109) := by
  have p := (onset n).mpr u
  have a := emission g e n
  have b := received g e n
  rw [if_pos p] at a
  rw [if_pos p,h,if_pos rfl] at b
  refine ⟨a,b,fun w => ?_⟩
  have z := ((within g e dense n _ (by decide)).mp w).2.1
  rw [h] at z
  contradiction

def firstLosses (m : Nat) : Faults := fun n => decide (n<3+m)

theorem first (g : Prepared x start) (dense : Bool) (m : Nat) :
    test dense (trial x (firstLosses m)) (visit*(3+m)+2109) ∧
      ∀s,s<visit*(3+m)+2109 → ¬test dense (trial x (firstLosses m)) s := by
  constructor
  · exact (retry g _ dense (by omega) (by simp [firstLosses])).2.2
  intro s l h
  obtain ⟨n,rfl,_,u⟩ := (delivered g _ _ _).mp h
  rw [firstLosses,decide_eq_false_iff_not] at u
  unfold visit at l
  omega

theorem infinitely_often (g : Prepared x start) (e : Faults)
    (h : ∀m,∃n,m≤n ∧ e n=false) (dense : Bool) :
    ∀u,∃t,u≤t ∧ test dense (trial x e) t := by
  intro u
  obtain ⟨n,a,b⟩ := h (u+3)
  exact ⟨visit*n+2109,by unfold visit;omega,(retry g e dense (by omega) b).2.2⟩

end Rule30.TagRelay.Apex.Siren.Drop
