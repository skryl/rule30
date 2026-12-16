import Rule30.DrumPitchLogicIntakeDelayWire

/-! A single physical chain on the nine-way line. The initial front
is a computed three-input gate. From slot j the only eligible data
lamp has index eight, so the next receipt is at P+9j+8. The schedule
depends on P alone. Its gaps grow without bound. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay.Affine
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def chosen (P i : Nat) : Bool :=
  if i=0 then true
  else if P+8≤i ∧ (i-(P+8))%9=0 then chosen P ((i-(P+8))/9)
  else false
termination_by i
decreasing_by omega

theorem previous (P i : Nat) :
    chosen P i=true ↔ i=0 ∨ ∃j,chosen P j=true ∧ i=P+9*j+8 := by
  rw [chosen]
  split
  · exact ⟨fun _ => Or.inl (by assumption),fun _ => rfl⟩
  split
  · constructor
    · intro h;exact Or.inr ⟨_,h,by omega⟩
    intro h
    obtain e | ⟨j,x,hj⟩ := h
    · omega
    rw [show (i-(P+8))/9=j by omega]
    exact x
  constructor
  · intro h;contradiction
  intro h
  obtain e | ⟨j,_,hj⟩ := h <;> omega

theorem first (P : Nat) : chosen P 0=true := (previous P 0).2 (Or.inl rfl)

theorem next {P j : Nat} (h : chosen P j=true) : chosen P (P+9*j+8)=true :=
  (previous P _).2 (Or.inr ⟨j,h,rfl⟩)

theorem gap {P j : Nat} (h : chosen P j=true) :
    ∀i,j<i → i<P+9*j+8 → chosen P i=false := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro i lo hi
    by_cases e : chosen P i=true
    · obtain z | ⟨n,a,t⟩ := (previous P i).1 e
      · omega
      obtain z | ⟨k,b,u⟩ := (previous P j).1 h
      · omega
      have f := ih k (by omega) b n (by omega) (by omega)
      rw [f] at a
      contradiction
    exact Bool.eq_false_iff.mpr e

def dates (P : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => P+9*dates P n+8

theorem visits (P n : Nat) : n≤dates P n ∧ chosen P (dates P n)=true := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,first P⟩
  | succ n ih => rw [dates];exact ⟨by omega,next ih.2⟩

/-- This concerns the controller schedule. It is not a general
obstruction to other encodings of the same observations. -/
theorem notPeriodic (P start d : Nat) (hd : 0<d) :
    ∃i,start≤i ∧ chosen P (i+d)≠chosen P i := by
  obtain ⟨l,h⟩ := visits P (start+d)
  refine ⟨dates P (start+d),by omega,?_⟩
  rw [gap h (_+d) (by omega) (by omega),h]
  decide

def schedule (P : Nat) : Schedule where
  live := chosen P
  first := first P
  spaced := by
    intro i
    by_cases h : chosen P i=true
    · rw [gap h (i+1) (by omega) (by omega),Bool.and_false]
    rw [Bool.eq_false_iff.mpr h,Bool.false_and]

def capped (P N : Nat) : Schedule where
  live := fun i => chosen P i && decide (i≤N)
  first := by simp [first]
  spaced := by
    intro i
    have h := (schedule P).spaced i
    change (chosen P i && chosen P (i+1))=false at h
    cases e : chosen P i <;> cases k : chosen P (i+1) <;> simp_all

theorem cap_agrees (P N i : Nat) (small : i≤N) : (capped P N).live i=chosen P i := by
  simp [capped,small]

theorem cap_cycle (P N i : Nat) (large : N+1≤i) :
    (capped P N).live (i+1)=(capped P N).live i := by
  simp [capped,show ¬i+1≤N by omega,show ¬i≤N by omega]

/-- All nine data samples participate in the input equation.
The last clause additionally tests both settings of the actual
source lamp on the next receipt. -/
def Law (x : Row) (P : Nat) (b : Bool) (i : Nat) :=
  Observed x i ∧
  (input x i=true ↔ (i=0 ∧ b=true) ∨
    ∃j k,k<9 ∧ data x j k=true ∧ i=P+9*j+k) ∧
  ∀j,chosen P j=true → i=P+9*j+8 → Carries x j i

variable (P : Nat) (p : Schedule) (f : Ternary.Gate) (r a c d : Bool) (tail : Row)

theorem law (i : Nat) (agree : ∀t,t≤i → p.live t=chosen P t) :
    Law (row p f r a c d tail) P (f a c d) i := by
  refine ⟨observed p f r a c d tail i,?_,?_⟩
  · rw [(pins p f r a c d tail i).1,agree i (Nat.le_refl _),Bool.and_eq_true,previous]
    constructor
    · rintro ⟨z | ⟨j,h,e⟩,b⟩
      · exact Or.inl ⟨z,b⟩
      refine Or.inr ⟨j,8,by decide,?_,e⟩
      rw [((observed p f r a c d tail j).2.2 8 (by decide)).1,(pins p f r a c d tail j).1,
        agree j (by omega),h,b]
      rfl
    rintro (⟨z,b⟩ | ⟨j,k,small,w,e⟩)
    · exact ⟨Or.inl z,b⟩
    rw [((observed p f r a c d tail j).2.2 k small).1,(pins p f r a c d tail j).1,
      agree j (by omega),Bool.and_eq_true,Bool.and_eq_true] at w
    have z := beq_iff_eq.mp w.1
    exact ⟨Or.inr ⟨j,w.2.1,by omega⟩,w.2.2⟩
  intro j h e
  let n := P+8*j+7
  have z : i=j+1+n := by unfold n;omega
  have a' : p.live j=true := (agree j (by omega)).trans h
  have t : p.live (j+1+n)=true := by rw [←z,agree i (Nat.le_refl _),e];exact next h
  rw [z]
  apply transfer p f r a c d tail j n a' _ t
  intro v l
  rw [agree _ (by omega)]
  exact gap h _ (by omega) (by omega)

theorem initial_phase : phaseAt (row p f r a c d tail) 0=r := by
  rw [(pins p f r a c d tail 0).2,register,state,(by decide : ∀x y,rear (mk x y)=y)]

/-- Infinite chain. Only the three input sites vary. The command
stream uses the explicitly nonperiodic schedule above. -/
theorem literal :
    ∃x : Row,(∀i,8581≤i → x i=tail i) ∧
      ∀a c d,let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        phaseAt y 0=r ∧ ∀i,Law y P (f a c d) i := by
  let s := source (schedule P) f r
  refine ⟨(Ternary.path f).row s false false false tail,
    (Ternary.path f).exterior s false false false tail,?_⟩
  intro a c d
  dsimp only
  rw [Fold.put]
  exact ⟨initial_phase (schedule P) f r a c d tail,
    fun i => law P (schedule P) f r a c d tail i (fun _ _ => rfl)⟩

/-- An arbitrary finite horizon admits ultimately periodic western
stock. The horizon is chosen before initialization. -/
theorem finite (N : Nat) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,8581≤i → x i=tail i) ∧
      ∀a c d,let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        phaseAt y 0=r ∧ ∀i,i≤N → Law y P (f a c d) i := by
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

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay.Affine
