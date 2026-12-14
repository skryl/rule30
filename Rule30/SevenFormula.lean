import Rule30.SevenSlots
import Rule30.FiveFormula

/-!
A second physical realization of arbitrary finite Boolean formulas.
A slot can perform any five-cycle in either direction. Each conjunction
uses a commutator of two such cycles, with no extra conjugation slots.
The layout has an elementary time bound and reports the output
infinitely often on a moving trajectory.
-/
namespace Rule30.Routing.Seven.Circuit
open Rule30.Packet
abbrev Formula := Pulse.Five.Formula
abbrev Goal := Fin 24

def cycle (g : Goal) (s : State) : State :=
  [[1,2,3,4,0,5,6],[1,2,4,0,3,5,6],[1,3,4,2,0,5,6],[1,3,0,4,2,5,6],
   [1,4,3,0,2,5,6],[1,4,0,2,3,5,6],[2,3,1,4,0,5,6],[2,4,1,0,3,5,6],
   [2,4,3,1,0,5,6],[2,0,3,4,1,5,6],[2,3,4,0,1,5,6],[2,0,4,1,3,5,6],
   [3,2,4,1,0,5,6],[3,4,0,1,2,5,6],[3,4,1,2,0,5,6],[3,0,4,2,1,5,6],
   [3,2,0,4,1,5,6],[3,0,1,4,2,5,6],[4,2,3,0,1,5,6],[4,3,0,2,1,5,6],
   [4,3,1,0,2,5,6],[4,0,3,1,2,5,6],[4,2,0,1,3,5,6],[4,0,1,2,3,5,6]][g.val]![s.val]!

def inv (g : Goal) : Goal := [23,17,21,11,15,9,22,16,19,5,13,3,20,10,18,4,7,1,14,8,12,2,6,0][g.val]!
def lhs (g : Goal) : Goal := [7,6,9,7,11,6,1,0,3,1,5,0,3,1,1,0,4,2,2,0,0,1,2,3][g.val]!
def rhs (g : Goal) : Goal := [3,5,10,4,8,2,2,4,4,10,2,8,0,14,5,12,0,9,10,16,3,13,1,7][g.val]!

private def bits (g : Goal) : Nat := [0x121ca7,0x26237,0xe6237,0x50b5f,0x16457,0xd6457,0x27636,0x84af6,
   0x175092,0x1a7289,0x1269af,0x1a18ef,0xd593b,0x36cba,0x1b3289,0x4051f,
   0x610bb,0x8c75d,0x79dc9,0x86237,0x49345,0x6e562,0x2d09d,0xae562][g.val]!

def short (g : Goal) : List Bool := (List.range 21).map (bits g).testBit

def rotate (g : Goal) : Slot := ⟨short g ++ clock 21, by simp [short]⟩
def blank : Slot := ⟨clock 42,by simp⟩

set_option maxHeartbeats 4000000 in
private theorem realization (g : Goal) (s : State) :
    result (short g) s = cycle g s := by decide +revert +kernel

theorem rotate_ok (g : Goal) (s : State) : result (rotate g).val s = cycle g s := by
  change result (short g ++ clock 21) s = _
  rw [result_append,id_clock 3,realization]

theorem blank_ok (s : State) : result blank.val s = s := id_clock 6 s

def choose (g : Goal) (u : Bool) (s : State) : State := if u then cycle g s else s

private theorem opposite (g : Goal) (u : Bool) (s : State) :
    choose (inv g) u (cycle g s) = choose g (!u) s := by decide +revert +kernel

private theorem commutator (g : Goal) (u v : Bool) (s : State) :
    choose (inv (rhs g)) v (choose (inv (lhs g)) u
      (choose (rhs g) v (choose (lhs g) u s))) = choose g (u && v) s := by
  decide +revert +kernel

variable {α : Type}

/-- An input slot executes one cycle conditionally. A constant
slot executes the same cycle unconditionally. -/
def program : Formula α → Goal → List (Select α)
  | .zero, _ => []
  | .atom x, g => [.query x blank (rotate g)]
  | .neg f, g => .fixed (rotate g) :: program f (inv g)
  | .both a b, g =>
    program a (lhs g) ++ program b (rhs g) ++
      program a (inv (lhs g)) ++ program b (inv (rhs g))

private theorem append (u : α → Bool) (p q : List (Select α)) (s : State) :
    compute u (p++q) s = compute u q (compute u p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons h p ih => simp only [List.cons_append,compute,ih]

theorem correct (u : α → Bool) (f : Formula α) (g : Goal) (s : State) :
    compute u (program f g) s = choose g (f.eval u) s := by
  induction f generalizing g s with
  | zero => rfl
  | atom x =>
    simp only [program,compute,Select.get,Pulse.Five.Formula.eval,choose]
    by_cases e : u x = true <;> simp [e,blank_ok,rotate_ok]
  | neg f ih => rw [program,compute,Select.get,rotate_ok,ih,opposite,Pulse.Five.Formula.eval]
  | both a b ia ib =>
    simp only [program,append,ia,ib,commutator,Pulse.Five.Formula.eval]

theorem length (f : Formula α) (g : Goal) : (program f g).length ≤ 4^f.depth := by
  induction f generalizing g with
  | zero | atom => simp [program,Pulse.Five.Formula.depth]
  | neg f ih =>
    have h := ih (inv g)
    have pos : 0 < 4^f.depth := Nat.pow_pos (by decide)
    rw [program,List.length_cons,Pulse.Five.Formula.depth,Nat.pow_succ]
    omega
  | both a b ia ib =>
    have h := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_left a.depth b.depth)
    have k := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_right a.depth b.depth)
    have A := ia (lhs g)
    have B := ib (rhs g)
    have C := ia (inv (lhs g))
    have D := ib (inv (rhs g))
    simp only [program,List.length_append,Pulse.Five.Formula.depth,Nat.pow_succ]
    omega

def initial (f : Formula α) (u : α → Bool) := start u (program f 0) 0
def slots (f : Formula α) := span 0 (program f 0).length

theorem bound (f : Formula α) : 3*slots f+1 ≤ 8^(4^f.depth) := by
  have h := Seven.bound 0 (program f 0).length
  rw [show 3*0+1=1 by decide,Nat.mul_one] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (length f 0))

theorem layout (f : Formula α) (i : Int) : Literal (fun u => initial f u i) :=
  literal (program f 0) 0 i

theorem finite (f : Formula α) (u : α → Bool) (i : Int) :
    (i < -260-7693*(slots f:Int) → initial f u i = ground i) ∧
    (6 ≤ i → initial f u i = false) := by
  have e := exteriors u (program f 0) 0 i
  rw [show stop (7*span 0 (program f 0).length) = -260-7693*(slots f:Int)
    by unfold stop slots; omega] at e
  exact e

/-- The logical answer reappears every 112 ticks, 49 sites farther left.
This is a scheduled moving readout, with no intervention in the orbit. -/
theorem physical (f : Formula α) (u : α → Bool) (k : Nat) :
    run (initial f u) (672*slots f+112*k) (5-294*(slots f:Int)-49*(k:Int)) = f.eval u := by
  have h := (readout u (program f 0) 0 k).2 5 (by decide)
  have cell (b : Bool) : (word (choose 0 b 0)).testBit 5 = b := by decide +revert +kernel
  rw [correct,cell,frame] at h
  unfold initial slots
  rw [h]
  congr 1 <;> omega

/-- Two independently selected operations suffice for a standalone AND.
Each true bit advances along states 0, 2, 1. Only the last sets bit 5. -/
def conjunction (x y : α) : List (Select α) :=
  [.query x blank (rotate 6), .query y blank (rotate 6)]

theorem and_gate (x y : α) (v : α → Bool) (k : Nat) :
    run (start v (conjunction x y) 0) (6720+112*k) (-2935-49*(k:Int)) = (v x && v y) := by
  have h := (readout v (conjunction x y) 0 k).2 5 (by decide)
  have bit : (word (compute v (conjunction x y) 0)).testBit 5 = (v x && v y) := by
    by_cases a : v x = true <;> by_cases b : v y = true <;>
      simp [conjunction,compute,Select.get,a,b,rotate_ok,blank_ok] <;> decide +kernel
  rw [bit,frame,show span 0 (conjunction x y).length = 10 by rfl] at h
  rw [h]
  congr 1 <;> omega

end Rule30.Routing.Seven.Circuit
