import Rule30.HiddenTileLive

/-! The two regenerated switch sites are complementary. The
separate data site is selected by the command stream. A single
data change affects the new output exactly when the generated
switch is set. -/
namespace Rule30.HiddenTile.Live
open Turn (Command)
open Restart (realized)

variable {x y : Row} {j : Int} {b : Bool} {a : Command}

theorem Ready.command (h : Ready x j b a y) :
    Turn.Ready (run x 10) (j-4) a.keep (generated a b) y := by
  obtain ⟨g,p⟩ := h.reached
  constructor
  · have u := p 137 (by decide)
    rw [show j-141+↑(137:Nat)=j-4 by omega,word,Nat.testBit_two_pow_mul_add _
      (Turn.small _),if_neg (by decide : ¬137<137),Nat.sub_self] at u
    cases q : a.keep <;> rw [q] at u <;> exact u
  intro i hi
  by_cases l : i<j-141
  · have z : ∀ r<j-141, run x 10 r=Turn.paint (j-4) a y r := by
      apply realized (d:=10) (t:=0) (c:=phase)
      · intro r hr
        rw [run,h.2 _ (by omega),paint,if_pos (by omega)]
      intro t ht
      rw [Nat.zero_add,show j-141-↑(10:Nat)-↑(0:Nat)=j-151 by omega]
      exact g t ht
    rw [z i l,Turn.paint,Turn.paint,if_pos (by omega),if_pos (by omega)]
  let k := (i-(j-141)).toNat
  have u := p k (by unfold k;omega)
  rw [show j-141+↑k=i by unfold k;omega,word,
    Nat.testBit_two_pow_mul_add _ (Turn.small _),if_pos (by unfold k;omega)] at u
  rw [u,Turn.paint,if_neg (by omega),show j-4-137=j-141 by omega]

theorem Ready.cells (h : Ready x j b a y) :
    run x 10 (j-6)=b ∧ run x 10 (j-5)=(!b) ∧ run x 10 (j-4)=a.keep := by
  have c := h.command
  have p := c.pulse.1 135 (by decide)
  have q := c.pulse.1 136 (by decide)
  rw [show j-4-137+↑(135:Nat)=j-6 by omega] at p
  rw [show j-4-137+↑(136:Nat)=j-5 by omega] at q
  rw [p,q,c.1]
  obtain ⟨k,f⟩ := a
  cases k <;> cases f <;> cases b <;> decide

theorem Ready.next (h : Ready x j b a y) :
    run x 88 (j-63)=a.action b ∧ ∀ i<j-63, run x 88 i=y i := by
  have g := h.command.next
  rwa [←run_add,show j-4-59=j-63 by omega,action] at g

def write (x : Row) (j : Int) (v : Bool) := Register.set (run x 10) (j-4) v

theorem Ready.changed (h : Ready x j b a y) (v : Bool) :
    run (write x j v) 78 (j-63)=((b && v) ^^ a.flip) ∧
      ∀ i<j-63, run (write x j v) 78 i=y i := by
  have g := (h.command.change v).next
  rw [show j-4-59=j-63 by omega] at g
  have p : (generated a b).action v=((b && v) ^^ a.flip) := by
    simp only [generated,Turn.Command.action,Bool.and_comm]
  rw [p] at g
  exact g

theorem Ready.pivotal (h : Ready x j b a y) :
    run (write x j (!a.keep)) 78 (j-63)≠run x 88 (j-63) ↔ b=true := by
  rw [(h.changed _).1,h.next.1]
  obtain ⟨k,f⟩ := a
  cases k <;> cases f <;> cases b <;> decide

end Rule30.HiddenTile.Live
