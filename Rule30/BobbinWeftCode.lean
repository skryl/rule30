import Rule30.BobbinWeftResume

/-! Arbitrary Boolean tests and payload functions compile into
literal input slots by the synchronized five-rule gate compiler.
The source program is chosen before either input is known. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Fifo.Circuit (Program translate evaluate)
open Fifo.Circuit.Sync (date board)
set_option Elab.async false
set_option maxRecDepth 12000

structure Task where
  accept : Word → Bool
  fields : List (Word → Word → Bool)
  raw : Bool
  safe : raw=true → ∀x y,accept x=false → ∀i,
    line source (fields.map (fun f => f x y)) i≠[]

def array (f : Word → Bool) (gs : List (Word → Word → Bool)) : Task :=
  ⟨f,gs,false,fun h => (Bool.false_ne_true h).elim⟩

variable (p : Task)

def values (x y : Word) := p.fields.map (fun f => f x y)
def target (n : Nat) (w : Word) :=
  route p.raw (p.accept (w.take n)) (values p (w.take n) (w.drop n))

def functions (n m : Nat) : List ((Fin (n+m) → Bool) → Bool) :=
  List.ofFn fun i : Fin (originSize p.fields.length) =>
    fun a => ((target p n (List.ofFn a))[i.val]?).getD false

def plan (n m : Nat) : Program (Fin (n+m)) := translate (n+m) (functions p n m)

def assign (x y : Word) : Fin (x.length+y.length) → Bool :=
  fun i => ((x++y)[i.val]?).getD false

def duration (n m : Nat) := date (plan p n m)+
  (15*(plan p n m).length+(plan p n m).length%5)
def circuit (x y : Word) := board (assign x y) (plan p x.length y.length)

theorem fields (x y : Word) : (values p x y).length=p.fields.length := List.length_map _

theorem assembled (x y : Word) : List.ofFn (assign x y)=x++y := by
  apply List.ext_getElem
  · simp
  intro i _ h
  rw [List.getElem_ofFn,assign,List.getElem?_eq_getElem h]
  rfl

theorem effective (x y : Word) :
    evaluate (assign x y) (plan p x.length y.length)=route p.raw (p.accept x) (values p x y) := by
  rw [plan,Fifo.Circuit.translated,functions]
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,routeSize,fields]
  intro i _ h
  rw [List.getElem_map,List.getElem_ofFn,assembled,target,List.take_left,List.drop_left,
    List.getElem?_eq_getElem h]
  rfl

theorem arity (n m : Nat) : (plan p n m).length=originSize p.fields.length := by
  rw [plan,translate,List.length_map,functions,List.length_ofFn]

private theorem modShift {t : Nat} (h : phase t=0) (n : Nat) :
    phase (t+(15*originSize n+originSize n%5))=2 := by
  have g : t%5=0 := congrArg Fin.val h
  apply Fin.ext
  change (t+(15*originSize n+originSize n%5))%5=2
  unfold originSize
  omega

theorem alignment (x y : Word) : phase (duration p x.length y.length)=2 := by
  unfold duration
  rw [arity]
  exact modShift (Fifo.Circuit.Sync.phaseZero (assign x y) (plan p x.length y.length)) _

theorem written (x y : Word) :
    Shot (circuit p x y) (duration p x.length y.length) p.raw (p.accept x) (values p x y) := by
  refine ⟨alignment p x y,?_⟩
  have e := Fifo.Circuit.Sync.continued (assign x y) (plan p x.length y.length) 0
  rw [Nat.add_zero,Nat.add_zero,effective] at e
  refine e.trans ?_
  rw [arity,←fields p x y,←routeSize p.raw (p.accept x),routed]

end Rule30.ForwardLoom.Bobbin.Weft
