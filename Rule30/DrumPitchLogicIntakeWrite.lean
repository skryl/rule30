import Rule30.DrumPitchLogicIntakeGates

/-! The same eastern cells, first receipt and quiet transport can
feed any two-bit update in place of the second nine-way card. Both
outputs become actual inputs to the following slot. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair.Write
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

variable (p : Program) {R : Nat} (h : 2≤R) (a c : Bool) (tail : Row)

def source : Source := ⟨Logic.script p R,positive p h⟩

theorem stored (j : Nat) :
    Stored p R j (stepBy ((source p h).base a c tail) (120+20*R*j)) (state p (mk c a) j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,state]
    exact fun m => ((source p h).transfer a c tail m).1
  | succ j ih =>
    have z := ih.enter.1.store h
    rw [toRelease,←stepBy_add,show 1+(20*R-1)=20*R by omega,←stepBy_add] at z
    rw [state,Nat.mul_succ,←Nat.add_assoc]
    exact z

theorem observe (j : Nat) :
    let y := Penta.Tern.frame ((source p h).grid a c tail) (120+20*R*j)
    let u := state p (mk c a) j
    y (-1)=front u ∧ y 2=rear u ∧ y 4=status u ∧ Signals y R u ∧ Fresh p R j y u := by
  have z := (stored p h a c tail j).enter
  rw [place,←Source.frameAt] at z
  obtain ⟨v,w⟩ := Door.pins (z.1 0)
  exact ⟨v,w,z.2,(runSlot h (z.1 0)).2,z.1⟩

theorem periodic (start d : Nat) (hd : 0<d) (cycle : ∀j,start≤j → p (j+d)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats ((source p h).row a c tail) := by
  apply (source p h).repeating a c tail (20*R) start d (by omega) hd
  · intro j l; simp only [source,Logic.script,cycle j l]
  exact fun j _ => (stored p h a c tail j).left h

/-- The front is the second arrival and the rear is the first. -/
def select (f g : Bool → Bool → Bool) : Update :=
  fun u => mk (f (rear u) (front u)) (g (rear u) (front u))

/-- One common ultimately periodic west implements both chosen
truth tables at fixed times and sites for all four input pairs. -/
theorem realize (f g : Bool → Bool → Bool) :
    ∃s : Source,∀a c tail,
      let x := s.row a c tail
      Rotor.Front.Pulse.eventuallyRepeats x ∧
      x 15=a ∧ x 54=c ∧ run x 485 (-217)=a ∧
      run x 4697 (-2161)=c ∧ run x 4697 (-2158)=a ∧
      run x 6257 (-2881)=f a c ∧ run x 6257 (-2878)=g a c ∧
      run x 6257 (-2876)=(!(f a c && g a c)) := by
  let q : Program := fun _ => select f g
  have l : 2≤(2:Nat) := by decide
  let s := source q l
  refine ⟨s,?_⟩
  intro a c tail
  obtain ⟨t,u⟩ := s.inputs a c tail
  have e := periodic q l a c tail 0 1 (by decide) (fun _ _ => rfl)
  have r := (s.firstCard a c tail).2.2.1
  have v := observe q l a c tail 0
  have w := observe q l a c tail 1
  dsimp only at r v w
  have b : ∀i j,front (mk i j)=i := by decide
  have d : ∀i j,rear (mk i j)=j := by decide
  rw [Source.location] at r
  simp only [state,q,select,status,b,d,Source.location] at v w
  exact ⟨e,t,u,r,v.1,v.2.1,w.1,w.2.1,w.2.2.1⟩

/-- A single row works for all four assignments. Only the two
initial sites are set. Every observation uses ordinary Rule 30. -/
theorem literal (f g : Bool → Bool → Bool) (tail : Row) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,2533≤i → x i=tail i) ∧
      ∀a c,
        let y := EdgeTrain.put (EdgeTrain.put x 15 a) 54 c
        run y 485 (-217)=a ∧ run y 4697 (-2161)=c ∧ run y 4697 (-2158)=a ∧
        run y 6257 (-2881)=f a c ∧ run y 6257 (-2878)=g a c ∧
        run y 6257 (-2876)=(!(f a c && g a c)) := by
  obtain ⟨s,r⟩ := realize f g
  refine ⟨s.row false false tail,(r false false tail).1,s.exterior false false tail,?_⟩
  intro a c
  have e : EdgeTrain.put (EdgeTrain.put (s.row false false tail) 15 a) 54 c=s.row a c tail := by
    funext i
    by_cases k : i=54
    · subst i;exact (s.inputs a c tail).2.symm
    rw [EdgeTrain.put,if_neg k]
    by_cases l : i=15
    · subst i;exact (s.inputs a c tail).1.symm
    rw [EdgeTrain.put,if_neg l]
    exact s.only false false tail a c i l k
  dsimp only
  rw [e]
  exact (r a c tail).2.2.2

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair.Write
