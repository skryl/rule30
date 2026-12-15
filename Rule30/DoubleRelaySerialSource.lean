import Rule30.DoubleRelaySerial

/-!
The low choice consumes the second appendant alone and exhausts.
The high choice consumes both in order and repeats forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial

def step (d : Data) (n : Nat) := command d (atPhase d n)
def result (d : Data) (b : Bool) (n : Nat) : State :=
  if b=true ∨ n<turns d then labelAt d b (atPhase d n) else 0
def queue (d : Data) (b : Bool) (n : Nat) : Word :=
  if b=true ∨ n<turns d then tape d b (atPhase d n) else []

def here (d : Data) (b : Bool) (n : Nat) : CTS.Config (tag d) :=
  ⟨⟨atPhase d n,inside d n⟩,queue d b n⟩

theorem first (d : Data) (b : Bool) (n : Nat) (u : n<turns d) :
    result d b n=labelAt d b n ∧ queue d b n=tape d b n := by
  simp [result,queue,atPhase,u,Nat.mod_eq_of_lt u]

theorem initial (d : Data) (b : Bool) :
    result d b 0=pending b ∧ here d b 0=CTS.initial (tag d) [b,true] := by
  obtain ⟨h,e⟩ := first d b 0 (by unfold turns;omega)
  rw [h,here,e]
  exact ⟨rfl,rfl⟩

theorem phaseStep (d : Data) (n : Nat) :
    atPhase d (n+1)=(atPhase d n+1)%turns d := (Nat.mod_add_mod n (turns d) 1).symm

theorem advance (d : Data) (b : Bool) (n : Nat) :
    step d n (result d b n)=result d b (n+1) ∧
      pop (appendant d (atPhase d n)) (queue d b n)=queue d b (n+1) := by
  by_cases l : n<turns d
  · obtain ⟨e,g⟩ := first d b n l
    rw [e,g,step,atPhase,Nat.mod_eq_of_lt l]
    by_cases u : n+1<turns d
    · rw [(first d b _ u).1,(first d b _ u).2]
      exact advances d b _ (by unfold turns at u;omega)
    rw [show n=span d+2 by unfold turns at l u;omega,result,queue,
      show atPhase d (span d+2+1)=0 from Nat.mod_self _]
    have g := wrap d b
    cases b <;> simpa [turns] using g
  cases b
  · simp [step,result,queue,show ¬n+1<turns d by omega,l,zero,pop]
  simp only [step,result,queue,true_or,if_true,phaseStep]
  have z := inside d n
  by_cases u : atPhase d n+1<turns d
  · rw [Nat.mod_eq_of_lt u]
    exact advances d true _ (by unfold turns at u;omega)
  rw [show atPhase d n=span d+2 by unfold turns at z u;omega,
    show (span d+2+1)%turns d=0 from Nat.mod_self _]
  exact wrap d true

theorem ordinary (d : Data) (b : Bool) (n : Nat) (v : ¬CTS.halted (here d b n)) :
    CTS.next (here d b n)=here d b (n+1) := by
  have g : queue d b n≠[] := v
  simp only [here,phaseStep]
  rw [←(advance d b n).2,CTS.next]
  cases e : queue d b n with
  | nil => contradiction
  | cons h w => rfl

theorem decoded (d : Data) (b : Bool) (n : Nat) :
    (result d b n=0 ↔ queue d b n=[]) ∧ symbol (result d b n)=(queue d b n).headD false := by
  rw [result,queue]
  split
  · exact decodes _ _ _
  exact ⟨iff_of_true rfl rfl,rfl⟩

theorem exhausted (d : Data) (b : Bool) (n : Nat) :
    result d b n=0 ↔ b=false ∧ short d≤n := by
  rw [(decoded _ _ _).1]
  have e := d.pos
  have z := inside d n
  cases b
  · by_cases l : n<turns d
    · rw [(first d false n l).2]
      match n with
      | 0 => simp [tape,short]
      | 1 => simp [tape,short]
      | j+2 =>
        rw [tape,List.drop_eq_nil_iff,size]
        simp [short]
    simp [queue,l]
    unfold turns span at l;unfold short;omega
  simp only [queue,true_or,if_true,Bool.true_eq_false,false_and,iff_false]
  generalize u : atPhase d n=p at *
  match p with
  | 0 => simp [tape]
  | 1 => simp [tape]
  | i+2 =>
    rw [tape,List.drop_eq_nil_iff,size,if_pos rfl]
    unfold turns at z;omega

theorem material (d : Data) (b : Bool) (i : Nat) (l : i≤span d) :
    queue d b (i+2)=(block d b).drop i ∧
      symbol (result d b (i+2))=((block d b)[i]?).getD false := by
  have e := (first d b (i+2) (by unfold turns;omega)).2
  rw [(decoded _ _ _).2,e,tape]
  refine ⟨rfl,?_⟩
  rw [←List.head?_drop]
  cases (block d b).drop i <;> rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
