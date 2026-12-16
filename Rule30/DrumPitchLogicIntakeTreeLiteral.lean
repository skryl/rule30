import Rule30.DrumPitchLogicIntakeTreeWire

/-! A computed Boolean signal fans out on the entire ternary
address tree. All 3^n corresponding inputs at depth n carry that
same signal. When it is high the moving input trace has unbounded
gaps. The infinite western schedule is chosen in advance. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Law (x : Row) (P : Nat) (b : Bool) (i : Nat) :=
  Observed x i ∧ Delay.input x i=(chosen P i && b) ∧
  (Delay.input x i=true ↔ (i=0 ∧ b=true) ∨ ∃j k,k<9 ∧ Delay.data x j k=true ∧ i=P+9*j+k) ∧
  ∀j t,chosen P j=true → i=P+9*j+outlet t → Carries x j t i

variable (P : Nat) (p : Delay.Schedule) (f : Ternary.Gate) (r a c d : Bool) (tail : Row)

theorem law (i : Nat) (agree : ∀j,j≤i → p.live j=chosen P j) :
    Law (row p f r a c d tail) P (f a c d) i := by
  have h := (pins p f r a c d tail i).1
  rw [agree i (Nat.le_refl _)] at h
  refine ⟨observed p f r a c d tail i,h,?_,?_⟩
  · rw [h,Bool.and_eq_true,previous]
    constructor
    · rintro ⟨z | ⟨j,k,l,s,e⟩,b⟩
      · exact Or.inl ⟨z,b⟩
      refine Or.inr ⟨j,2+3*k,by omega,?_,by omega⟩
      rw [((observed p f r a c d tail j).2.2 (2+3*k) (by omega)).1,(pins p f r a c d tail j).1,
        agree _ (by omega),l,b,show (2+3*k)%3=2 by omega];rfl
    rintro (⟨z,b⟩ | ⟨j,k,small,w,e⟩)
    · exact ⟨Or.inl z,b⟩
    rw [((observed p f r a c d tail j).2.2 k small).1,(pins p f r a c d tail j).1,
      agree j (by omega),Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at w
    exact ⟨Or.inr ⟨j,k/3,w.1.1,by omega,by omega⟩,w.1.2⟩
  intro j t on e
  have l : j<i := by unfold outlet at e;omega
  apply transfer p f r a c d tail j i t l ((agree j (by omega)).trans on)
  rw [agree i (Nat.le_refl _),e,show P+9*j+outlet t=P+9*j+2+3*t.val by unfold outlet;omega]
  exact child on t.isLt

theorem initial_phase : Delay.phaseAt (row p f r a c d tail) 0=r := by
  rw [(pins p f r a c d tail 0).2,Delay.register,Delay.state,(by decide : ∀x y,rear (mk x y)=y)]

theorem literal :
    ∃x : Row,(∀i,8581≤i → x i=tail i) ∧
      ∀a c d,let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        Delay.phaseAt y 0=r ∧ ∀i,Law y P (f a c d) i := by
  let s := source (schedule P) f r
  refine ⟨(Ternary.path f).row s false false false tail,
    (Ternary.path f).exterior s false false false tail,?_⟩
  intro a c d
  dsimp only
  rw [Fold.put]
  exact ⟨initial_phase (schedule P) f r a c d tail,
    fun i => law P (schedule P) f r a c d tail i (fun _ _ => rfl)⟩

theorem finite (N : Nat) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,8581≤i → x i=tail i) ∧
      ∀a c d,let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        Delay.phaseAt y 0=r ∧ ∀i,i≤N → Law y P (f a c d) i := by
  let s := source (capped P N) f r
  refine ⟨(Ternary.path f).row s false false false tail,
    periodic (capped P N) f r false false false tail (N+1) 1 (by decide) (cap_cycle P N),
    (Ternary.path f).exterior s false false false tail,?_⟩
  intro a c d
  dsimp only
  rw [Fold.put]
  exact ⟨initial_phase (capped P N) f r a c d tail,
    fun i h => law P (capped P N) f r a c d tail i
      (fun j l => cap_agrees P N j (Nat.le_trans l h))⟩

theorem copies {x : Row} {b : Bool} (h : ∀i,Law x P b i) (n : Nat) :
    (∀t : Fin (3^n),Delay.input x (node P n t.val)=b) ∧
    ∀s t : Fin (3^n),node P n s.val=node P n t.val → s=t := by
  constructor
  · intro t
    rw [(h _).2.1,present,Bool.true_and]
  intro s t e
  exact Fin.ext (unique P n s.isLt t.isLt e)

/-- The moving input trace when the root signal is high. -/
theorem notPeriodic {x : Row} (h : ∀i,Law x P true i) (start d : Nat) (hd : 0<d) :
    ∃i,start≤i ∧ Delay.input x (i+d)≠Delay.input x i := by
  obtain ⟨l,z,t⟩ := gap P (start+d)
  refine ⟨rightEdge P (start+d),by omega,?_⟩
  rw [(h _).2.1,(h _).2.1,t d hd (by omega),z]
  decide

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
