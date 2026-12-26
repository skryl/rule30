import Rule30.SuccinctWestWaves
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandCode

/-! Exact moving backgrounds that already carry a WestEight token
cannot serve as transparent spacers for a distant operand. The
whole eight-cell gate window is protected at every tick once the
first seventeen eastern cells continue the background. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Command Barrier
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def carries (x : Row) (c : Op) : Prop := word x (-9) 9=token c

def cut (v : Nat) : Nat :=
  if v=342 then 17 else if v=369 ∨ v=426 ∨ v=427 then 16 else 15

def strip (x : Row) (o : Int) := word x (o-67) 67

theorem bounds (v : Nat) : 15≤cut v ∧ cut v≤17 := by
  unfold cut
  split <;> first | decide | split <;> decide

theorem cuts : ∀n : Fin 205,∀m : Fin 5,∀u : Bool,
    word (member n.val) (-9) 9=token ⟨m,u⟩ →
    width (kind n.val)=67 ∧ token ⟨m,u⟩≠344 ∧ token ⟨m,u⟩≠368 := by
  decide +kernel

theorem filters : ∀n : Fin 205,∀m : Fin 5,∀u : Bool,
    word (member n.val) (-9) 9=token ⟨m,u⟩ →
    width (kind n.val)=67 ∧
      test (strip (member n.val) (↑(cut (token ⟨m,u⟩)))) := by
  unfold test
  decide +kernel

variable {x y : Row} {c : Op}

theorem safe (d : Drifts x) (k : carries x c) :
    Periodic x 67 ∧ test (strip x (↑(cut (token c)))) := by
  obtain ⟨n,rfl⟩ := classify_row d
  have q := filters n c.m c.u k
  refine ⟨?_,q.2⟩
  intro i
  simp only [member,pattern,q.1]
  congr 2
  rw [←Int.add_sub_assoc]
  omega

theorem tiles {o : Int} (p : Periodic x 67) (u : ∀i<o,y i=x i) :
    ribbon (strip x o) y o := by
  intro k i a
  rw [u _ (by omega),strip,takeWord _ _ _ _ a,
    show o-67*↑k-67+↑i=o-67+↑i-67*↑k by omega]
  exact (multiple p _ k).symm

/-- The western cells and only the first seventeen sites east of
the contact suffice. Later inputs can differ arbitrarily, including
their periods. This comparison uses the same strips for every t. -/
theorem window (d : Drifts x) (k : carries x c)
    (u : ∀i<17,y i=x i) (t : Nat) (j : Int) (l : j≤7) :
    run y t (j-↑(t/8))=run x t (j-↑(t/8)) := by
  obtain ⟨p,q⟩ := safe d k
  have e := bounds (token c)
  have g := isolation q (tiles p fun i a => u i (by omega)) (tiles p fun _ _ => rfl)
    (t/8) (t%8) (j-↑(t/8)) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at g
  exact g

end Rule30.Succinct.West.Wave
