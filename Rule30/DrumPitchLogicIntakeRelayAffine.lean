import Rule30.DrumPitchLogicIntakeRelayWire

/-! An exact nine-way affine receive equation with two independently
selectable bits and their computed parity. Every transmission can
be tested by changing just its physical source lamp. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Law (x : Row) (P : Nat) (a c : Bool) (i : Nat) :=
  Observed x i ∧
  (∀n,i=dates P n → input x i=front (payload (mk c a) n) ∧
    phaseAt x i=rear (payload (mk c a) n)) ∧
  (input x i=true ↔ (i=0 ∧ c=true) ∨ (i=2 ∧ a=true) ∨ (i=4 ∧ xor a c=true) ∨
    ∃j k,k<9 ∧ data x j k=true ∧ i=P+9*j+k) ∧
  ∀n,i=P+9*dates P n+8 → Carries x (dates P n) (dates P (n+1)) (dates P (n+2)) i

variable (P : Nat) (p : Delay.Schedule) (a c : Bool) (tail : Row)

private theorem atVisit {i : Nat} (h : Through p P i)
    (b : input (row p a c tail) i=true) : ∃n,dates P n=i := by
  rw [(pins p a c tail i).1,h _ (Nat.le_refl _),Bool.and_eq_true] at b
  exact (visits P i).1 b.1

private theorem seeds : ∀a c,
    front (payload (mk c a) 0)=c ∧ front (payload (mk c a) 1)=a ∧
    front (payload (mk c a) 2)=xor a c := by decide

theorem law (i : Nat) (h : Through p P i) : Law (row p a c tail) P a c i := by
  refine ⟨observed p a c tail i,?_,?_,?_⟩
  · intro n e
    subst i
    exact received p a c tail h
  · constructor
    · intro b
      obtain ⟨n,rfl⟩ := atVisit P p a c tail h b
      obtain _ | _ | _ | n := n
      · rw [(received p a c tail h).1,(seeds a c).1] at b
        exact Or.inl ⟨rfl,b⟩
      · rw [(received p a c tail h).1,(seeds a c).2.1] at b
        exact Or.inr (Or.inl ⟨rfl,b⟩)
      · rw [(received p a c tail h).1,(seeds a c).2.2] at b
        exact Or.inr (Or.inr (Or.inl ⟨rfl,b⟩))
      exact Or.inr (Or.inr (Or.inr ⟨dates P n,8,by decide,
        (transfer p a c tail (n:=n) h).1.trans b,rfl⟩))
    rintro (⟨rfl,b⟩ | ⟨rfl,b⟩ | ⟨rfl,b⟩ | ⟨j,k,small,s,e⟩)
    · exact (received p a c tail (P:=P) (n:=0) h).1.trans ((seeds a c).1.trans b)
    · exact (received p a c tail (P:=P) (n:=1) h).1.trans ((seeds a c).2.1.trans b)
    · exact (received p a c tail (P:=P) (n:=2) h).1.trans ((seeds a c).2.2.trans b)
    have v := s
    rw [((observed p a c tail j).2.2 k small).1,Bool.and_eq_true] at v
    have z := beq_iff_eq.mp v.1
    subst k
    obtain ⟨n,rfl⟩ := atVisit P p a c tail (h.prefix (by omega)) v.2
    have t : i=dates P (n+3) := e
    subst i
    exact (transfer p a c tail (P:=P) (n:=n) h).1.symm.trans s
  intro n e
  have t : i=dates P (n+3) := e
  subst i
  exact transfer p a c tail (P:=P) (n:=n) h

/-- All four initial pairs on one background. Only +15 and +54
are changed. No writes are needed to realize the receive law. -/
theorem literal :
    ∃x : Row,(∀i,2533≤i → x i=tail i) ∧
      ∀a c,let y := EdgeTrain.put (EdgeTrain.put x 15 a) 54 c
        ∀i,Law y P a c i := by
  refine ⟨row (schedule P) false false tail,(source (schedule P)).exterior false false tail,?_⟩
  intro a c
  dsimp only
  rw [put]
  exact fun i => law P (schedule P) a c tail i (fun _ _ => rfl)

/-- An arbitrary preselected horizon with eventually periodic
western supply, including every wire that arrives by the horizon. -/
theorem finite (N : Nat) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,2533≤i → x i=tail i) ∧
      ∀a c,let y := EdgeTrain.put (EdgeTrain.put x 15 a) 54 c
        ∀i,i≤N → Law y P a c i := by
  let p := capped P N
  refine ⟨row p false false tail,periodic p false false tail (N+1) 1 (by decide) (cap_cycle P N),
    (source p).exterior false false tail,?_⟩
  intro a c
  dsimp only
  rw [put]
  exact fun i h => law P p a c tail i (fun j l => cap_agrees P N j (Nat.le_trans l h))

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
