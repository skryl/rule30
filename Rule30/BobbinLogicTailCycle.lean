import Rule30.BobbinLogicTailFrame

/-!
A finite list of local conditions sufficient for unlimited cyclic-tag
steps. A switch reads the reversed pending stack and echoes every bit
until a second end marker changes stacks once more.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
open HiddenTile.Ivy.Fifo (Word cursor takeOne)
set_option Elab.async false

def echo (b : Bool) : Word := [b]

def Echoes (a : Block) (returnTo : Program) :=
  Valid false echo a (fun _ => a.test) returnTo

theorem reverse {a : Block} {u : Program} (h : Echoes a u) (x y : Word) :
    turns (board a.test x y) (162*x.length+81) = board u (y++x).reverse [] := by
  induction x generalizing y with
  | nil => rw [List.append_nil]; exact Valid.flip h y
  | cons b x ih =>
    rw [List.length_cons,
      show 162*(x.length+1)+81=span echo+(162*x.length+81) by
        rw [show span echo=162 by rfl];omega,turns.add,Valid.consume h,ih]
    rw [List.append_assoc]
    rfl

def rule (w : Word) (b : Bool) : Word := if b then w else []

def advance (p : CTS.Program) (i : Fin p.size) := cursor p (i.val+1)

theorem next (p : CTS.Program) (t : Nat) :
    advance p (cursor p t)=cursor p (t+1) := Fin.ext (Nat.mod_add_mod _ _ _)

structure Plan (p : CTS.Program) where
  active : Fin p.size → Bool → Block
  moving : Fin p.size → Block

variable {p : CTS.Program} (d : Plan p)

def WorksFor (i : Fin p.size) (e : Bool) :=
  Valid e (rule (p.rules i)) (d.active i e)
    (fun b => (d.active (advance p i) (e && (rule (p.rules i) b).isEmpty)).test)
    (d.moving i).test

def Closed := ∀i, Echoes (d.moving i) (d.active i true).test ∧ ∀e, WorksFor d i e

instance : Decidable (Closed d) := by
  unfold Closed WorksFor Echoes Valid Works Guard Drift.Sends
  infer_instance

def check := decide (Closed d)

def act (i : Fin p.size) (x y : Word) := board (d.active i y.isEmpty).test x y
def stopped : State := ⟨3,[]⟩
def readout (i : Fin p.size) (x y : Word) := if x=[] then stopped else act d i x y

theorem transfer (h : Closed d) (i : Fin p.size) (y : Word) (w : y≠[]) :
    turns (act d i [] y) (81+(162*y.length+81)) = act d i y [] := by
  have z : y.isEmpty=false := by cases y <;> simp_all only [List.isEmpty_nil,
    List.isEmpty_cons,ne_eq,not_true_eq_false,false_implies]
  have m := Valid.flip ((h i).2 false) y
  have a := reverse (h i).1 y.reverse []
  rw [List.nil_append,List.reverse_reverse,List.length_reverse] at a
  rw [act,z,turns.add,m,a]
  rfl

theorem halt (h : Closed d) (i : Fin p.size) :
    turns (act d i [] []) 81=stopped := Valid.halt ((h i).2 true)

theorem consume (h : Closed d) (i : Fin p.size) (b : Bool) (x y : Word) :
    turns (act d i (b::x) y) (span (rule (p.rules i))) =
      act d (advance p i) x (y++rule (p.rules i) b) := by
  have q := Valid.consume ((h i).2 y.isEmpty) b x y
  have e : (y++rule (p.rules i) b).isEmpty=(y.isEmpty && (rule (p.rules i) b).isEmpty) := by
    cases y <;> rfl
  rw [act,act,e]
  exact q

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
