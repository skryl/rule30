import Rule30.BobbinLogicReturnCallsAgesDirectFold
import Rule30.BobbinLogicTailDirectResult

/-! Relax the direct controller test to equality after a single sweep.
All checkpoints use this same shift, including at stack changes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open HiddenTile.Ivy.Fifo (Word cursor)
open Tail (Program value store rule echo)
set_option Elab.async false
set_option maxRecDepth 12000

def Valid (e : Bool) (w : Bool → Word) (c : Program) (f : Bool → Program) (t : Program) :=
  Works (Tail.Direct.cost w) (Tail.Direct.sizes w) c (Tail.Direct.out e w f t)

def Echoes (c t : Program) := Works 0 (fun _ => 1) c (Tail.Direct.echoOut c t)

variable {e : Bool} {w : Bool → Word} {c t : Program} {f : Bool → Program}

theorem Valid.consume (h : Valid e w c f t) (b : Bool) (x y : Word) :
    turns (turn (store c (b::x) y)) (Tail.Direct.span w)=turn (store (f b) x (y++w b)) := by
  rw [store,store,value,List.reverse_append,Tail.append,List.length_reverse]
  have a := run h (some b) (value x) (value y.reverse)
  simpa only [Tail.loaded,Reel.ticks_add,List.append_assoc,Tail.Direct.out,Tail.Direct.spare] using a

theorem Valid.flip (h : Valid false w c f t) (y : Word) :
    turns (turn (store c [] y)) (Tail.Direct.span w)=turn (store t y.reverse []) := by
  have a := run h none 0 (value y.reverse)
  simpa only [store,Tail.loaded,Tail.Direct.out,Tail.Direct.spare,List.append_assoc,
    show Reel.ticks 2 (value [].reverse)=[] by rfl,List.nil_append] using a

theorem Valid.halt (h : Valid true w c f t) :
    turns (turn (store c [] [])) (Tail.Direct.span w)=turn Tail.stopped := run h none 0 0

theorem echoValid (h : Echoes c t) : Valid false echo c (fun _ => c) t := by
  have y : Tail.Direct.echoOut c t=Tail.Direct.out false echo (fun _ => c) t := by
    funext m
    cases m with
    | none => rfl
    | some b => cases b <;> rfl
  rw [Echoes,y] at h
  exact h

theorem reverse (h : Echoes c t) (x y : Word) :
    turns (turn (store c x y)) (81*x.length+81)=turn (store t (y++x).reverse []) := by
  induction x generalizing y with
  | nil => rw [List.append_nil];exact Valid.flip (echoValid h) y
  | cons b x ih =>
    rw [List.length_cons,
      show 81*(x.length+1)+81=Tail.Direct.span echo+(81*x.length+81) by
        rw [show Tail.Direct.span echo=81 by rfl];omega,
      turns.add,Valid.consume (echoValid h),ih,List.append_assoc]
    rfl

variable {p : CTS.Program} (d : Tail.Direct.Plan p)

def WorksFor (i : Fin p.size) (e : Bool) :=
  Valid e (rule (p.rules i)) (d.active i e)
    (fun b => d.active (Tail.advance p i) (Seed.following p i e b)) (d.moving i)

def Closed := ∀i,Echoes (d.moving i) (d.active i true) ∧ ∀e,WorksFor d i e

attribute [local instance] Tail.Direct.chooseMode
instance : Decidable (Closed d) := by
  unfold Closed WorksFor Echoes Valid Works SendsTo Same
  infer_instance

def check := decide (Closed d)

theorem includes (h : Tail.Direct.Closed d) : Closed d :=
  fun i => ⟨ofExact (h i).1,fun e => ofExact ((h i).2 e)⟩

theorem transfer (h : Closed d) (i : Fin p.size) (y : Word) (a : y≠[]) :
    turns (turn (Tail.Direct.act d i [] y))
      (Tail.Direct.span (rule (p.rules i))+(81*y.length+81))=
      turn (Tail.Direct.act d i y []) := by
  have z : y.isEmpty=false := by cases y <;> simp_all only [List.isEmpty_nil,
    List.isEmpty_cons,ne_eq,not_true_eq_false,false_implies]
  have m := Valid.flip ((h i).2 false) y
  have b := reverse (h i).1 y.reverse []
  rw [List.nil_append,List.reverse_reverse,List.length_reverse] at b
  rw [Tail.Direct.act,z,turns.add,m,b]
  rfl

theorem halt (h : Closed d) (i : Fin p.size) :
    turns (turn (Tail.Direct.act d i [] [])) (Tail.Direct.span (rule (p.rules i)))=
      turn Tail.stopped := Valid.halt ((h i).2 true)

theorem consume (h : Closed d) (i : Fin p.size) (b : Bool) (x y : Word) :
    turns (turn (Tail.Direct.act d i (b::x) y)) (Tail.Direct.span (rule (p.rules i)))=
      turn (Tail.Direct.act d (Tail.advance p i) x (y++rule (p.rules i) b)) := by
  have q := Valid.consume ((h i).2 y.isEmpty) b x y
  have a : (y++rule (p.rules i) b).isEmpty=Seed.following p i y.isEmpty b := by
    cases y <;> rfl
  rw [Tail.Direct.act,Tail.Direct.act,a]
  exact q

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
