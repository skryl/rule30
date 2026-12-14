import Rule30.Quad.CommandRelayClock
import Rule30.Quad.CommandRelayPath
import Rule30.Quad.CommandRelayBits3

/-!
The four links compose. On input 11, changing just site 1625 at tick
7616 reverses all four recovered data bits and all four following
answers. Each later stage uses the whole row delivered to it.
-/
namespace Rule30.Quad.Command.Relay
open Stream
open Fresh (assign)

variable (p q : Bool)

theorem stage3 :
    l3.Ordinary (node3 p q) (!q || p) (!q) ∧
    Launch (node4 p q) (wire finish P.wire) (advance (a3 p q) l3.script) (Pair.nand p q) := by
  have z := Link.forward sound.2.2.2 (s:=finish) (v:=P.wire) rfl
    (stage2 p q).2 (ordinary3 p q)
  rw [show (!(!q || p) || !q)=Pair.nand p q by cases p <;> cases q <;> rfl] at z
  exact z

theorem editedStage3 :
    l3.Ordinary alt3 false false ∧
    Launch alt4 (wire finish P.wire) (advance changed3 l3.script) true :=
  Link.forward sound.2.2.2 (s:=finish) (v:=P.wire) rfl editedStage2.2 shifted3

theorem unedited :
    l0.Ordinary (node0 p q) (Pair.nand p q) (!p) ∧
    l1.Ordinary (node1 p q) (!p || q) (!p) ∧
    l2.Ordinary (node2 p q) (Pair.nand p q) (!q) ∧
    l3.Ordinary (node3 p q) (!q || p) (!q) ∧
    run (node4 p q) 8 1=Pair.nand p q :=
  ⟨(stage0 p q).1,(stage1 p q).1,(stage2 p q).1,(stage3 p q).1,(stage3 p q).2.value⟩

theorem intervention :
    run (initial true true) 7616 1625=true ∧
    replaced=assign (run (initial true true) 7616) 1625 false := by
  have a := editedStart.1
  rw [node0,←run_add] at a
  constructor
  · exact a
  rw [replaced,Link.edit,node0,←run_add]
  rfl

theorem sustained :
    l0.Readback replaced true false ∧
    l1.Ordinary alt1 false false ∧
    l2.Ordinary alt2 true false ∧
    l3.Ordinary alt3 false false ∧ run alt4 8 1=true :=
  ⟨editedStart.2.1,editedStage1.1,editedStage2.1,editedStage3.1,editedStage3.2.value⟩

theorem localTests :
    l0.Effective (node0 true true) ∧
    l1.Effective (node1 true false) ∧
    l2.Effective (node2 true true) ∧
    l3.Effective (node3 false true) :=
  ⟨Link.effective sound.1 (s:=next) (v:=P.wire) rfl (launch true true) edited0,
    Link.effective sound.2.1 (s:=second) (v:=P.wire) rfl (stage0 true false).2 edited1,
    Link.effective sound.2.2.1 (s:=third) (v:=P.wire) rfl (stage1 true true).2 edited2,
    Link.effective sound.2.2.2 (s:=finish) (v:=P.wire) rfl (stage2 false true).2 edited3⟩

theorem points :
    node1 p q=run (initial p q) 20128 ∧
    node2 p q=run (initial p q) 37808 ∧
    node3 p q=run (initial p q) 57392 ∧
    node4 p q=run (initial p q) 78064 := by
  simp only [node4,node3,node2,node1,node0,←run_add]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> decide +kernel

theorem updates :
    alt1=run replaced 12512 ∧ alt2=run replaced 30192 ∧
    alt3=run replaced 49776 ∧ alt4=run replaced 70448 := by
  simp only [alt4,alt3,alt2,alt1,←run_add]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> decide +kernel

theorem finalAnswers :
    run (initial p q) 78072 1=Pair.nand p q ∧ run replaced 70456 1=true := by
  have z := (stage3 p q).2.value
  have u := editedStage3.2.value
  rw [(points p q).2.2.2,←run_add] at z
  rw [updates.2.2.2,←run_add] at u
  exact ⟨z,u⟩

end Rule30.Quad.Command.Relay
