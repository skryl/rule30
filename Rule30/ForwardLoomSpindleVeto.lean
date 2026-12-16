import Rule30.ForwardLoomSpindleIndicator

/-! A causal check on all three positive inputs. After the real
three-zero remainder has been produced, changing one stationary
site moves the machine to the persistent 11 loop. This is a
diagnostic only. The natural NAND runs have no interventions. -/
namespace Rule30.ForwardLoom.Spindle.Nand
open HiddenTile.Holly (Phase data)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (source stride high)
open Bobbin.Logic (pair)

def last (a b : Bool) := due a b-1
def edit (a b : Bool) := stride*last a b
def revised (x : Row) (a b : Bool) (t : Nat) :=
  if t<edit a b then run x t else run (high (run x (edit a b))) (t-edit a b)
def heardEdit (x : Row) (a b : Bool) (t : Nat) :=
  ∀u,u<4096 → revised x a b (t+u) sensor=beat 0 u

variable {x y : Row} {a b : Bool} {n : Nat}

theorem steady (l : 2≤n) : value true true n=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  rw [Nat.add_comm,value]
  have h : path true true r=.fixed := by
    induction r with
    | zero => rfl
    | succ r ih => rw [path,ih];rfl
  rw [h];rfl

theorem zeros (h : (!(a && b))=true) :
    line source (pair a b) (5*last a b)=[false,false,false] ∧ value a b (last a b)=3 := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem raise (g : Aligned x control n 3) :
    x 7=false ∧ Aligned (high x) control n 0 ∧ ∀j,j≠7 → high x j=x j := by
  refine ⟨(g.word 7 (by decide)).symm,?_,Bobbin.one _⟩
  constructor
  · intro j l
    rw [Bobbin.one _ _ (by omega),g.base _ l]
  intro j h
  change j<8 at h
  have e : ∀r : Fin 8,(data 0).testBit r.val=
      (if (0:Int)+↑r.val=7 then true else (data 3).testBit r.val) := by decide
  rw [Bobbin.high,e ⟨j,h⟩,g.word j (by change j<10;omega)]

theorem Loaded.editable (g : Loaded x a b) (h : (!(a && b))=true) :
    let r := run x (edit a b)
    r 7=false ∧ Aligned (high r) control (7*last a b) 0 ∧ ∀j,j≠7 → high r j=r j := by
  have e := g.after (last a b)
  rw [(zeros h).2] at e
  exact raise e

theorem Loaded.alternate (g : Loaded x a b) (h : (!(a && b))=true)
    (u : Loaded y true true) (t : Nat) :
    revised x a b t sensor=run y t sensor ∧
    (detector.fires (revised x a b t) ↔ detector.fires (run y t)) := by
  rw [revised]
  split
  · rename_i l
    constructor
    · apply Decidable.byContradiction
      intro z
      obtain ⟨k,e,w⟩ := (g.loss u t).mp z
      have q := ((outcome _ _ _).mp w).2
      unfold edit last stride at l
      unfold stride at e
      omega
    apply iff_of_false _ (u.never t).2
    exact ((g.first h).2.2 t (by unfold stamp stride;unfold edit last stride at l;omega)).2
  rename_i l
  have p := g.editable h
  have q := u.after (last a b)
  rw [steady (by unfold last due;omega)] at q
  rw [Seven.commonTrace p.2.1 q,Seven.commonDetector p.2.1 q,
    ←run_add,show stride*last a b+(t-edit a b)=t by unfold edit at *;omega]
  exact ⟨rfl,Iff.rfl⟩

theorem Loaded.veto (g : Loaded x a b) (h : (!(a && b))=true) (t : Nat) :
    ¬heardEdit x a b t ∧ ¬detector.fires (revised x a b t) := by
  have u := starts true true
  refine ⟨?_,fun w => (u.never t).2 ((g.alternate h u t).2.mp w)⟩
  intro z
  apply (u.never t).1
  intro j l
  rw [←(g.alternate h u _).1]
  exact z j l

end Rule30.ForwardLoom.Spindle.Nand
