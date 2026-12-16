import Rule30.ForwardLoomBraidStore

/-! A small common checkpoint for two particular gates. The full 31-site
first record has a shorter period on the blank eastern tail. -/
namespace Rule30.ForwardLoom.Braid.Shelf.Example
open Packet (Has evolve)

def first : Record := ⟨6,true,true,false⟩
def second : Record := ⟨7,false,true,false⟩
def program : Tape := ⟨fun i => if i=0 then 6 else if i=512 then 7 else 12,
  fun i => decide (i=0 ∨ i=512)⟩
def seed : Row := fun j => if j< -11286 then false else program.row true j

theorem early {n : Nat} (hi : n≤512) :
    Slot (east seed (12*n)) (pos n) (program.log true n) := by
  have g := ((program.initial true).after n).slot
  rw [Nat.zero_add] at g
  apply g.same
  intro j lo _
  unfold pos at lo
  apply light_cone
  intro k h _
  exact if_neg (by omega)

theorem start : Slot seed 0 first := by
  have u := early (show 0≤512 by decide)
  rw [east_zero] at u
  exact u

theorem packet : Has seed (-22) 31 1153558459 := by
  have h := start.present
  have g := start.block
  have e : Has seed (-22) 22 (first.op.bits) := by
    intro i l
    simpa [view] using h i l
  have d : Has seed (-22+↑(22:Nat)) 9 first.state.word := by
    intro i l
    rw [show (-22:Int)+↑(22:Nat)=0 by decide]
    simpa [view] using g i l
  exact e.append d

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem cycle : evolve 1153558459 6144=1153558459 := by decide +kernel

theorem returned : Slot (east seed 6144) 0 first := by
  have h : Has seed (-22) (31+2*6144) 1153558459 := by
    intro i _
    by_cases z : i<31
    · exact packet i z
    rw [seed,if_neg (by omega),program.blank true _ (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by decide : 1153558459<2^31) (Nat.pow_le_pow_right (by decide) (by omega)))
  have g := h.after (m:=31) 6144 (by decide)
  rw [cycle] at g
  apply start.same
  intro j l u
  have e := (g (j+22).toNat (by omega)).symm.trans (packet _ (by omega))
  rw [show (-22:Int)+↑(6144:Nat)+↑(j+22).toNat=↑(6144:Nat)+j by omega,
    show (-22:Int)+↑(j+22).toNat=j by omega] at e
  exact e

theorem copied (n : Nat) (l : 0<n) (u : n≤512) : program.acc true n=false := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n;rfl
    have e : program.keys n=12 := by simp [program,z,show n≠512 by omega]
    rw [Tape.acc,e,ih (by omega) (by omega)]
    exact (by decide : ∀b : Bool,evaluate 12 false b=false) _

theorem live : Slot (east seed 6144) (-11264) second := by
  have g := early (show 512≤512 by decide)
  rw [Tape.log,copied _ (by decide) (by decide)] at g
  exact g

theorem demo : run seed 12 (-2)=false ∧ run seed 6156 6142=false ∧
    run seed 6156 (-5122)=true := by
  have a := returned.read.2.2.1
  have b := live.read.2.2.1
  rw [east,view_run,view,←run_add] at a b
  exact ⟨start.read.2.2.1,a,b⟩

def changed := edit (run seed 6144) 6152 false

theorem revise {x : Row} (h : Slot x 0 first) :
    Slot (edit x 8 false) 0 (first.inputs false true) := by
  apply Slot.load
  intro i l u
  by_cases d : i=8
  · subst i
    rfl
  rw [edit,if_neg (by omega)]
  by_cases b : i=0
  · subst i
    exact h.read.2.1
  exact (h.onlyInputs false true l u b d).symm

theorem edited (x : Row) : view (edit x 6152 false) 6144=edit (view x 6144) 8 false := by
  funext i
  simp only [view,edit]
  split <;> split <;> first | rfl | omega

theorem revised : Slot (view changed 6144) 0 (first.inputs false true) := by
  rw [changed,edited]
  exact revise returned

theorem preserved : Slot (view changed 6144) (-11264) second := by
  apply live.same
  intro i _ u
  exact if_neg (show (6152:Int)≠6144+i by omega)

theorem demoChanged : run changed 12 6142=true ∧ run changed 12 (-5122)=true := by
  have a := revised.read.2.2.1
  have b := preserved.read.2.2.1
  rw [view_run,view] at a b
  exact ⟨a,b⟩

end Rule30.ForwardLoom.Braid.Shelf.Example
