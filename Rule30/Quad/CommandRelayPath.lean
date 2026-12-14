import Rule30.Quad.CommandRelayStart
import Rule30.Quad.CommandRelayBits2

/-!
The next source is the actual receiving implication. Only one edit
to the first archive is needed for the second trajectory.
-/
namespace Rule30.Quad.Command.Relay
open Stream

def replaced := l0.edit (node0 true true) true
def alt1 := run replaced l0.rest
def alt2 := run alt1 l1.span
def alt3 := run alt2 l2.span
def alt4 := run alt3 l3.span

variable (p q : Bool)

theorem stage0 :
    l0.Ordinary (node0 p q) (Pair.nand p q) (!p) ∧
    Launch (node1 p q) (wire next P.wire) (a1 p q) (!p || q) := by
  have z := Link.forward sound.1 (s:=next) (v:=P.wire) rfl (launch p q) (ordinary0 p q)
  rw [show (!Pair.nand p q || !p)=(!p || q) by cases p <;> cases q <;> rfl] at z
  exact z

theorem stage1 :
    l1.Ordinary (node1 p q) (!p || q) (!p) ∧
    Launch (node2 p q) (wire second P.wire) (a2 p q) (Pair.nand p q) := by
  have z := Link.forward sound.2.1 (s:=second) (v:=P.wire) rfl
    (stage0 p q).2 (ordinary1 p q)
  rw [show (!(!p || q) || !p)=Pair.nand p q by cases p <;> cases q <;> rfl] at z
  exact z

theorem stage2 :
    l2.Ordinary (node2 p q) (Pair.nand p q) (!q) ∧
    Launch (node3 p q) (wire third P.wire) (a3 p q) (!q || p) := by
  have z := Link.forward sound.2.2.1 (s:=third) (v:=P.wire) rfl
    (stage1 p q).2 (ordinary2 p q)
  rw [show (!Pair.nand p q || !q)=(!q || p) by cases p <;> cases q <;> rfl] at z
  exact z

theorem editedStart :
    run (node0 true true) l0.time l0.address=true ∧
    l0.Readback replaced true false ∧
    Launch alt1 (wire next P.wire) changed1 false :=
  Link.switch sound.1 (s:=next) (v:=P.wire) rfl
    (launch true true) (edited0 false true)

theorem editedStage1 :
    l1.Ordinary alt1 false false ∧ Launch alt2 (wire second P.wire) changed2 true :=
  Link.forward sound.2.1 (s:=second) (v:=P.wire) rfl editedStart.2.2 shifted1

theorem editedStage2 :
    l2.Ordinary alt2 true false ∧ Launch alt3 (wire third P.wire) changed3 false :=
  Link.forward sound.2.2.1 (s:=third) (v:=P.wire) rfl editedStage1.2 shifted2

end Rule30.Quad.Command.Relay
