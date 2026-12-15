import Rule30.DoubleTapeQuadWatchProgram

/-!
An unrestricted collection of marked transitions. One round tests
each source state once, leaving the actual transformation until
the fourth test. At most one of the four probes can fire.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch

abbrev Flags := Nat → State → Bool

def edge (p : Script) (mark : Flags) : Program := fun k =>
  let i := k/4
  let q : State := ⟨k%4,by omega⟩
  ⟨mark i q,q,if q=3 then p i else id⟩

theorem edge_slot (p : Script) (m : Flags) (i : Nat) (q : State) :
    edge p m (4*i+q.val)=⟨m i q,q,if q=3 then p i else id⟩ := by
  simp [edge,show (4*i+q.val)/4=i by omega,show (4*i+q.val)%4=q.val by omega]

theorem edge_round (p : Script) (m : Flags) (s : State) (i : Nat) :
    current (edge p m) s (4*i)=state p s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,current,current,current,current,ih,step]
    rw [show 4*i+3=4*i+(3:State).val by rfl,edge_slot,
      show 4*i+2=4*i+(2:State).val by rfl,edge_slot,
      show 4*i+1=4*i+(1:State).val by rfl,edge_slot]
    rw [show edge p m (4*i)=_ from edge_slot p m i 0]
    rfl

theorem edge_input (p : Script) (m : Flags) (s : State) (i : Nat) (q : State) :
    current (edge p m) s (4*i+q.val)=state p s i := by
  have e0 := edge_slot p m i 0
  have e1 := edge_slot p m i 1
  have e2 := edge_slot p m i 2
  rw [show (0:State).val=0 by rfl,Nat.add_zero] at e0
  rw [show (1:State).val=1 by rfl] at e1
  rw [show (2:State).val=2 by rfl] at e2
  rcases cases4 q with rfl|rfl|rfl|rfl
  · exact edge_round p m s i
  · rw [show (1:State).val=1 by rfl,current,e0,edge_round];rfl
  · rw [show (2:State).val=2 by rfl,current,current,e1,e0,edge_round];rfl
  rw [show (3:State).val=3 by rfl,current,current,current,e2,e1,e0,edge_round];rfl

theorem marked (p : Script) (m : Flags) (s : State) (t : Nat) :
    detector.fires (run (input (edge p m) s) t) ↔
      ∃ i, t=39960*i+9990*(state p s i).val+3330 ∧ m i (state p s i)=true := by
  rw [report]
  constructor
  · rintro ⟨k,rfl,b,y⟩
    let q : State := ⟨k%4,by omega⟩
    have eq : k=4*(k/4)+q.val := by dsimp [q];omega
    rw [eq,edge_slot] at b
    rw [eq,edge_input,edge_slot] at y
    change state p s (k/4)=q at y
    exact ⟨k/4,by rw [y];omega,by rw [y];exact b⟩
  rintro ⟨i,rfl,b⟩
  refine ⟨4*i+(state p s i).val,by omega,?_,?_⟩
  · rw [edge_slot];exact b
  rw [edge_slot,edge_input]

def rise (p : Script) (bit : State → Bool) : Flags :=
  fun i q => !(bit q) && bit (p i q)

theorem rising (p : Script) (bit : State → Bool) (s : State) (t : Nat) :
    detector.fires (run (input (edge p (rise p bit)) s) t) ↔
      ∃ i, t=39960*i+9990*(state p s i).val+3330 ∧
        bit (state p s i)=false ∧ bit (state p s (i+1))=true := by
  rw [marked]
  apply exists_congr
  intro i
  simp only [rise,step,Bool.and_eq_true,Bool.not_eq_true']

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
