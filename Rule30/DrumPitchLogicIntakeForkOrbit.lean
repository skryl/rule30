import Rule30.DrumPitchLogicIntakeForkClock

/-! The root front is high. Its phase is the bit at +15. The two
ordinary trajectories have identical initial rows off that cell.
Both use the same clock and every slot displays a choose card. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Observed (x : Row) (i : Nat) :=
  Relay.phaseAt x (i+1)=xor (Relay.phaseAt x i) (Relay.input x i) ∧
  (∀k,0<k → k<54 → Penta.Tern.pin (Relay.scene x i) k=false) ∧
  ∀k,k<9 → Relay.data x i k=(Relay.input x i && (k==digit (Relay.phaseAt x i))) ∧
    Relay.report x i k=false

variable (p : Delay.Schedule) (a : Bool) (tail : Row)

def source : Pair.Source := ⟨program p,positive p⟩
def row := (source p).row a true tail
def base := (source p).base a true tail
def atSlot (j : Nat) := stepBy (base p a tail) (120+54*j)

theorem put : EdgeTrain.put (row p false tail) 15 a=row p a tail := by
  funext i
  by_cases l : i=15
  · subst i;exact ((source p).inputs a true tail).1.symm
  rw [EdgeTrain.put,if_neg l]
  by_cases k : i=54
  · subst i
    exact ((source p).inputs false true tail).2.trans ((source p).inputs a true tail).2.symm
  exact (source p).only false true tail a true i l k

theorem initial : Loaded p 0 (stepBy (base p a tail) 120) a := by
  intro m
  rw [p.first,Delay.label,if_pos rfl,(Logic.packet _).1,register,mode,
    (by decide : ∀b,pair 0 b=mk true b)]
  exact ((source p).transfer a true tail m).1

theorem stored (j : Nat) : Loaded p j (atSlot p a tail j) a := by
  have z := (initial p a tail).later j
  rw [Nat.zero_add,←stepBy_add] at z
  exact z

private theorem alignedPanel (s : Pair.Source) (b c : Bool) (tail : Row) (j : Nat) :
    film (stepBy (s.base b c tail) (120+54*j))=Relay.scene (s.row b c tail) j := by
  have e := s.frameAt b c tail
  unfold Pair.Source.grid at e
  rw [place,Relay.scene,e]

theorem panel (j : Nat) : film (atSlot p a tail j)=Relay.scene (row p a tail) j :=
  alignedPanel (source p) a true tail j

theorem display (j : Nat) : Display (Relay.scene (row p a tail) j) (visible p j a) := by
  rw [←panel]
  exact (stored p a tail j).next.2

theorem pins (j : Nat) :
    Relay.input (row p a tail) j=front (visible p j a) ∧
    Relay.phaseAt (row p a tail) j=rear (visible p j a) := by
  have z := display p a tail j
  exact ⟨z.1,z.2.1⟩

theorem observed (j : Nat) : Observed (row p a tail) j := by
  obtain ⟨v,w,z,t⟩ := display p a tail j
  refine ⟨?_,z,?_⟩
  · rw [(pins p a tail (j+1)).2,(pins p a tail j).2,(pins p a tail j).1,phase]
  intro k l
  rw [(pins p a tail j).1,(pins p a tail j).2]
  exact ⟨(t k l).1.trans (slots _ ⟨k,l⟩).1,(t k l).2⟩

theorem periodic (start n : Nat) (hn : 0<n)
    (cycle : ∀i,start≤i → program p (i+n)=program p i) :
    Rotor.Front.Pulse.eventuallyRepeats (row p a tail) := by
  apply (source p).repeating a true tail 54 start n (by decide) hn cycle
  exact fun j _ => (stored p a tail j).west

theorem starts : Relay.input (row p a tail) 0=true ∧ Relay.phaseAt (row p a tail) 0=a := by
  rw [(pins p a tail 0).1,(pins p a tail 0).2,visible,p.first,register,mode]
  cases a <;> exact ⟨rfl,rfl⟩

theorem sent {P n : Nat} (w : Bool) (h : Through p P (date P w n)) :
    Relay.data (row p a tail) (date P w n) (digit (phaseAt w n))=(a==w) := by
  have t := (display p a tail (date P w n)).2.2.2 (digit (phaseAt w n))
    (by have := bounds (phaseAt w n);omega)
  rw [value w a h] at t
  have z := (facts (stage (visit w n)) a).2 w (fires w n).1
  rw [branch,(fires w n).2] at z
  exact t.1.trans z

theorem received {P n : Nat} (w : Bool) (h : Through p P (date P w (n+1))) :
    Relay.input (row p a tail) (date P w (n+1))=(a==w) := by
  rw [(pins p a tail _).1,value w a h,(signals w a n).1]

theorem receiveLaw {P i : Nat} (h : Through p P i) :
    Relay.input (row p a tail) i=true ↔ i=0 ∨
      ∃j k,k<9 ∧ Relay.data (row p a tail) j k=true ∧ i=P+9*j+k := by
  rw [(pins p a tail _).1,high a h]
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      have z := sent p a tail a (h.prefix (Nat.le_of_lt (advances P a n)))
      exact Or.inr ⟨date P a n,digit (phaseAt a n),(by have := bounds (phaseAt a n);omega),
        z.trans (by simp),rfl⟩
  rintro (rfl | ⟨j,k,l,b,t⟩)
  · exact ⟨0,rfl⟩
  rw [((observed p a tail j).2.2 k l).1,(pins p a tail j).1,(pins p a tail j).2,
    Bool.and_eq_true,beq_iff_eq] at b
  have r := h.prefix (show j≤i by omega)
  obtain ⟨n,rfl⟩ := (high a r).1 b.1
  have q := b.2
  rw [value a a r,(fires a n).2] at q
  exact ⟨n+1,by rw [date,←q,t]⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
