import Rule30.BobbinLogicTailDirect
import Rule30.BobbinLogicTailCycle

/-! Three finite branch checks for both halves of one unframed controller.
No header words are used. The two stacks need no size bound. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
open HiddenTile.Ivy.Fifo (Word cursor)
set_option Elab.async false

def cost (w : Bool → Word) := 37*max (w false).length (w true).length - 68
def span (w : Bool → Word) := 81 + cost w
def sizes (w : Bool → Word) (m : Mode) := (w (m.getD true)).length

def out (empty : Bool) (w : Bool → Word) (f : Bool → Program) (target : Program) :
    Mode → Program
  | some b => ⟨(f b).middle ++ Reel.ticks 2 (value (w b).reverse), (f b).last⟩
  | none => ⟨[], if empty then [] else target.middle ++ target.last⟩

def Valid (empty : Bool) (w : Bool → Word) (c : Program)
    (f : Bool → Program) (target : Program) :=
  Works (cost w) (sizes w) c (out empty w f target)

def assemble (empty : Bool) (w : Bool → Word) (f : Bool → Program) (target : Program) :=
  compile (cost w) (sizes w) (out empty w f target)

theorem prepared (empty : Bool) (w : Bool → Word) (f : Bool → Program) (target : Program) :
    Valid empty w (assemble empty w f target) f target := by
  apply ready
  intro m
  unfold sizes cost
  cases m.getD true <;> omega

variable {e : Bool} {w : Bool → Word} {c : Program} {f : Bool → Program} {v : Program}

theorem Valid.consume (h : Valid e w c f v) (b : Bool) (x y : Word) :
    turns (store c (b::x) y) (span w) = store (f b) x (y++w b) := by
  rw [store,store,value,List.reverse_append,append,List.length_reverse]
  have a := run h (some b) (value x) (value y.reverse)
  simpa only [loaded,Reel.ticks_add,List.append_assoc,out,spare] using a

theorem Valid.flip (h : Valid false w c f v) (y : Word) :
    turns (store c [] y) (span w) = store v y.reverse [] := by
  have a := run h none 0 (value y.reverse)
  simpa only [store,loaded,out,spare,List.append_assoc,
    show Reel.ticks 2 (value [].reverse)=[] by rfl,List.nil_append] using a

theorem Valid.halt (h : Valid true w c f v) :
    turns (store c [] []) (span w) = ⟨3,[]⟩ := run h none 0 0

theorem echoValid : Echoes c v ↔ Valid false echo c (fun _ => c) v := by
  have e : echoOut c v=out false echo (fun _ => c) v := by
    funext m
    cases m with
    | none => rfl
    | some b => cases b <;> rfl
  rw [Echoes,e]
  rfl

theorem reverse (h : Echoes c v) (x y : Word) :
    turns (store c x y) (81*x.length+81) = store v (y++x).reverse [] := by
  have u := echoValid.mp h
  induction x generalizing y with
  | nil => rw [List.append_nil]; exact Valid.flip u y
  | cons b x ih =>
    rw [List.length_cons,
      show 81*(x.length+1)+81=span echo+(81*x.length+81) by
        rw [show span echo=81 by rfl];omega,turns.add,Valid.consume u,ih]
    rw [List.append_assoc]
    rfl

structure Plan (p : CTS.Program) where
  active : Fin p.size → Bool → Program
  moving : Fin p.size → Program

variable {p : CTS.Program} (d : Plan p)

def WorksFor (i : Fin p.size) (e : Bool) :=
  Valid e (rule (p.rules i)) (d.active i e)
    (fun b => d.active (advance p i) (e && (rule (p.rules i) b).isEmpty))
    (d.moving i)

def Closed := ∀i, Echoes (d.moving i) (d.active i true) ∧ ∀e, WorksFor d i e

private theorem branches (P : Mode → Prop) : (∀m, P m) ↔ P none ∧ ∀b, P (some b) := by
  constructor
  · exact fun h => ⟨h none,fun b => h (some b)⟩
  · rintro ⟨a,b⟩ (_|x)
    · exact a
    · exact b x

local instance chooseMode (P : Mode → Prop) [DecidablePred P] :
    Decidable (∀ m, P m) := decidable_of_iff _ (branches P).symm

instance : Decidable (Closed d) := by
  unfold Closed WorksFor Echoes Valid Works Drift.Sends
  infer_instance

def check := decide (Closed d)
def act (i : Fin p.size) (x y : Word) := store (d.active i y.isEmpty) x y
def readout (i : Fin p.size) (x y : Word) := if x=[] then stopped else act d i x y

theorem transfer (h : Closed d) (i : Fin p.size) (y : Word) (w : y≠[]) :
    turns (act d i [] y) (span (rule (p.rules i))+(81*y.length+81)) = act d i y [] := by
  have z : y.isEmpty=false := by cases y <;> simp_all only [List.isEmpty_nil,
    List.isEmpty_cons,ne_eq,not_true_eq_false,false_implies]
  have m := Valid.flip ((h i).2 false) y
  have a := reverse (h i).1 y.reverse []
  rw [List.nil_append,List.reverse_reverse,List.length_reverse] at a
  rw [act,z,turns.add,m,a]
  rfl

theorem halt (h : Closed d) (i : Fin p.size) :
    turns (act d i [] []) (span (rule (p.rules i)))=stopped := Valid.halt ((h i).2 true)

theorem consume (h : Closed d) (i : Fin p.size) (b : Bool) (x y : Word) :
    turns (act d i (b::x) y) (span (rule (p.rules i))) =
      act d (advance p i) x (y++rule (p.rules i) b) := by
  have q := Valid.consume ((h i).2 y.isEmpty) b x y
  have e : (y++rule (p.rules i) b).isEmpty=(y.isEmpty && (rule (p.rules i) b).isEmpty) := by
    cases y <;> rfl
  rw [act,act,e]
  exact q

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
