import Rule30.DrumPitchLogicIntakeForestSchedule

/-! The increasing address enumeration is the actual counter in
the western program. All inputs, phases and data are observed on
one ordinary orbit after the two independent eastern admissions. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {p : Delay.Schedule} {P n : Nat}

private theorem hold {l r : Nat} (h : l≤r) (dark : ∀k,l≤k → k<r → p.live k=false) :
    count p r=count p l := by
  induction r with
  | zero => rw [show l=0 by omega]
  | succ r ih =>
    by_cases e : l=r+1
    · rw [e]
    rw [count,dark r (by omega) (by omega),if_neg (by decide)]
    exact ih (by omega) (fun k v w => dark k v (by omega))

theorem clock (hp : 4≤P) (h : Through p P (marks P n)) :
    count p (marks P n)=n ∧ p.live (marks P n)=true := by
  refine ⟨?_,(h _ (Nat.le_refl _)).trans (arrive hp n)⟩
  induction n with
  | zero => rw [(start P).1,count]
  | succ n ih =>
    have l := spacing P hp n
    have z : p.live (marks P n)=true := (h _ (by omega)).trans (arrive hp n)
    have dark (k : Nat) (lo : marks P n+1≤k) (hi : k<marks P (n+1)) : p.live k=false :=
      (h k (by omega)).trans (gap hp (by omega) hi)
    rw [hold (by omega) dark,count,z,if_pos rfl,ih (h.prefix (by omega))]

def Observed (x : Row) (i : Nat) :=
  Relay.phaseAt x (i+1)=xor (Relay.phaseAt x i) (Relay.input x i) ∧
  (∀k,0<k → k<54 → Penta.Tern.pin (Relay.scene x i) k=false) ∧
  ∀k,k<9 → Relay.data x i k=(Relay.input x i && (k%3==2)) ∧ Relay.report x i k=false

variable (p : Delay.Schedule) (a c : Bool) (tail : Row)

def source : Pair.Source := ⟨program p,positive p⟩
def row := (source p).row a c tail
def base := (source p).base a c tail
def atSlot (j : Nat) := stepBy (base p a c tail) (120+54*j)

theorem put : EdgeTrain.put (EdgeTrain.put (row p false false tail) 15 a) 54 c=row p a c tail := by
  funext i
  by_cases k : i=54
  · subst i;exact ((source p).inputs a c tail).2.symm
  rw [EdgeTrain.put,if_neg k]
  by_cases l : i=15
  · subst i;exact ((source p).inputs a c tail).1.symm
  rw [EdgeTrain.put,if_neg l]
  exact (source p).only false false tail a c i l k

theorem initial : Loaded p 0 (stepBy (base p a c tail) 120) (mk c a) := by
  intro m
  rw [p.first,label,if_pos rfl,(Logic.packet _).1]
  exact ((source p).transfer a c tail m).1

theorem stored (j : Nat) : Loaded p j (atSlot p a c tail j) (mk c a) := by
  have z := (initial p a c tail).later j
  rw [Nat.zero_add,←stepBy_add] at z
  exact z

theorem panel (j : Nat) : film (atSlot p a c tail j)=Relay.scene (row p a c tail) j := by
  rw [atSlot,base,place,←Pair.Source.frameAt]
  rfl

theorem display (j : Nat) :
    Tree.Display (Relay.scene (row p a c tail) j) (visible p j (mk c a)) := by
  rw [←panel]
  exact (stored p a c tail j).next.2

theorem pins (j : Nat) :
    Relay.input (row p a c tail) j=front (visible p j (mk c a)) ∧
    Relay.phaseAt (row p a c tail) j=rear (visible p j (mk c a)) := by
  have z := display p a c tail j
  exact ⟨z.1,z.2.1⟩

theorem observed (j : Nat) : Observed (row p a c tail) j := by
  obtain ⟨v,w,z,t⟩ := display p a c tail j
  refine ⟨?_,z,?_⟩
  · rw [(pins p a c tail (j+1)).2,(pins p a c tail j).2,(pins p a c tail j).1,phase]
  intro k l
  rw [(pins p a c tail j).1]
  exact t k l

theorem marked (hp : 4≤P) (h : Through p P (marks P n)) :
    Relay.input (row p a c tail) (marks P n)=front (value (mk c a) n) ∧
    Relay.phaseAt (row p a c tail) (marks P n)=rear (value (mk c a) n) := by
  obtain ⟨l,t⟩ := clock hp h
  rw [(pins p a c tail _).1,(pins p a c tail _).2,visible,t,register,l,
    (by decide : ∀u,Delay.visible true u=u)]
  exact ⟨rfl,rfl⟩

theorem boundary (hp : 4≤P) {j : Nat} (h : Through p P j)
    (b : Relay.input (row p a c tail) j=true) : ∃n,marks P n=j := by
  rw [(pins p a c tail j).1,visible,(Delay.values _ _).2.2.1,Bool.and_eq_true,h _ (Nat.le_refl _)] at b
  exact (visits hp j).1 b.1

theorem periodic (start : Nat) (dark : ∀i,start≤i → p.live i=false) :
    Rotor.Front.Pulse.eventuallyRepeats (row p a c tail) := by
  apply (source p).repeating a c tail 54 start 1 (by decide) (by decide)
  · intro j l
    change program p (j+1)=program p j
    have w : ∀r,path false false r=Delay.waitSlot := by intro r;cases r <;> rfl
    rw [program,program,dark j l,dark (j+1) (by omega),dark (j+1+1) (by omega),w,w]
  exact fun j _ => (stored p a c tail j).west

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
