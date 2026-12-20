import Rule30.BobbinLogicReturnIndex

/-! Two independent input fields choose the side of a generated
phase-three high. A common alternating program uses that high to
start the selected source FIFO. The operands occur only in the fields. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line table tick)
open Energy (literal)
set_option Elab.async false

def valve (x y : State) := packet (Exact.key 1 x) (Exact.key 1 y)

def markedPage (x y : State) (b : Bool) : State :=
  ⟨0,if b then [3]++valve x y else valve x y++[3]⟩

theorem transfer (x y : State) (b : Bool) :
    turns (markedPage x y b) 8=if b then y else x := by
  have h : turns (markedPage x y b) 7=⟨1,Exact.key 1 (if b then y else x)⟩ := by
    cases b
    · have a := split (left (Exact.key 1 x) (Exact.key 1 y)) (Drift.Sends.empty early)
      rw [List.append_nil,List.append_nil] at a
      exact a
    have a := split (Drift.Sends.empty late) (right (Exact.key 1 x) (Exact.key 1 y))
    rw [List.nil_append,List.nil_append] at a
    rw [markedPage,if_pos rfl,if_pos rfl,valve]
    exact a
  rw [turns,h]
  exact Exact.unlock _ _

def positions (x y : State) : Table := fun i => markedPage x y (decide (i=2))

def leader (x y : State) (p q : Bool) := literal 1 (machine (positions x y) [p,q] false).ones

theorem operands (x y : State) (p q : Bool) :
    leader x y p q =
      literal 0 (decoder 2 (positions x y)) ++
        literal 0 (Exact.operand 1 q) ++ literal 1 (Exact.operand 0 p) := by
  simp only [leader,machine,List.length_cons,List.length_nil,Exact.fields,
    List.nil_append,Energy.literal,List.flatMap_append,show (0 : Digit).val=0 by rfl,
    List.replicate_zero,List.append_nil,List.append_assoc]

theorem fixedOperands (p q : Bool) :
    (literal 0 (Exact.operand 1 q)).length=5*(Exact.cap 1+96) ∧
    (literal 1 (Exact.operand 0 p)).length=5*(Exact.cap 0+96)+1 := by
  rw [Energy.size,Energy.size,Exact.operand,Exact.operand,Exact.node.length,Exact.node.length]
  exact ⟨rfl,rfl⟩

theorem andSignal (x y : State) (p q : Bool) :
    let w := leader x y p q
    read w (stamp w 15)=markedPage x y (p && q) := by
  dsimp only
  rw [Fifo.exact,leader,Energy.install]
  have h := select (positions x y) [p,q]
  have e : decide ([p,q].count true=2)=(p && q) := by cases p <;> cases q <;> rfl
  simp only [positions,e] at h
  exact h

theorem selected (x y : State) (p q : Bool) :
    turns (scan 0 (leader x y p q)) 23=if p && q then y else x := by
  have a := andSignal x y p q
  dsimp only at a
  rw [Fifo.exact] at a
  rw [show 23=15+8 by rfl,turns.add,a,transfer]

def gate (x y : Word) (p q : Bool) := leader (scan 0 x) (scan 0 y) p q

theorem capture (x y : Word) (p q : Bool) :
    let w := gate x y p q
    read w (stamp w 23)=scan 0 (if p && q then y else x) := by
  dsimp only
  rw [Fifo.exact,gate,selected]
  split <;> rfl

theorem gate_halt (x y : Word) (p q : Bool) :
    (∃t,line source (gate x y p q) t=[]) ↔
      ∃t,line source (if p && q then y else x) t=[] := by
  have a := capture x y p q
  dsimp only at a
  rw [Fifo.exact] at a
  rw [Fifo.halt,Fifo.halt,Depth.drop _ 23,a]

theorem gate_run (x y : Word) (p q : Bool) (i : Nat) :
    let w := gate x y p q
    let v := if p && q then y else x
    phase (stamp w 24+i)=phase (v.length+i) ∧
    line source w (stamp w 24+i)=line source v (v.length+i) := by
  let w := gate x y p q
  let v := if p && q then y else x
  have h : read w (stamp w 23)=read v 0 := capture x y p q
  dsimp only
  change phase (stamp w 24+i)=phase (v.length+i) ∧
    line source w (stamp w 24+i)=line source v (v.length+i)
  induction i with
  | zero =>
    have a := produced v 0
    rw [show line source v 0=v by rfl,Nat.zero_add] at a
    have b : (read v 0).write=phase v.length := by
      rw [read,scan.write,Nat.zero_add]
      rfl
    rw [Nat.add_zero,Nat.add_zero,show 24=23+1 by rfl,stamp,produced,←scan.write,←read,h,a]
    exact ⟨b,rfl⟩
  | succ i ih =>
    have eq : table source (stamp w 24+i)=table source (v.length+i) :=
      congrArg birth ih.1
    rw [←Nat.add_assoc,←Nat.add_assoc,phase.add,phase.add,ih.1,HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick _ v,eq,ih.2]
    exact ⟨rfl,rfl⟩

def loadGate (x y : Word) (p q : Bool) := leader (Exact.image x) (Exact.image y) p q

theorem load_run (x y : Word) (p q : Bool) (i : Nat) :
    let w := loadGate x y p q
    let v := if p && q then load y else load x
    phase (stamp w 24+i)=phase i ∧ line source w (stamp w 24+i)=line source v i := by
  have h : read (loadGate x y p q) (stamp (loadGate x y p q) 23)=
      Exact.image (if p && q then y else x) := by
    rw [Fifo.exact,loadGate,selected]
    split <;> rfl
  dsimp only
  apply Exact.after
  · rw [show 24=23+1 by rfl,stamp,←scan.write,←read,h]
    rfl
  rw [show 24=23+1 by rfl,stamp,produced,h,Exact.image.eq]
  split <;> rfl

theorem load_halt (x y : Word) (p q : Bool) :
    (∃t,line source (loadGate x y p q) t=[]) ↔
      ∃t,line source (if p && q then load y else load x) t=[] := by
  constructor
  · rintro ⟨j,h⟩
    have z := blank _ _ (stamp (loadGate x y p q) 24) h
    rw [Nat.add_comm] at z
    exact ⟨_,(load_run x y p q j).2.symm.trans z⟩
  rintro ⟨j,h⟩
  exact ⟨_,(load_run x y p q j).2.trans h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return
