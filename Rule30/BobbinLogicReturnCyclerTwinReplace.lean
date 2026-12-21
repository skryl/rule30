import Rule30.BobbinLogicReturnCyclerTwinReport

/-! A chosen spelling for each of the five frame fields preserves
the whole transition test. This applies to the incoming frame too.
Any positive duration absorbs one sweep of spelling differences. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Action (rep act below)
open Calls.Ages
set_option Elab.async false

def canonical (w : Tape) := Fold.spell (send 0 w).write (send 0 w).ones

def normalize (f : Frame) : Frame :=
  ⟨canonical f.front,canonical f.west,canonical f.middle,canonical f.east,canonical f.last⟩

theorem canonicalSame (w : Tape) : Fold.Same (canonical w) w := by
  rw [Fold.Same,canonical,Fold.spells]

theorem repeatSame {a b : Tape} (e : Fold.Same a b) (n : Nat) :
    Fold.Same (rep a n) (rep b n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact e.join ih

structure Like (f g : Frame) : Prop where
  front : Fold.Same f.front g.front
  layout : ∀x y, Fold.Same (word f x y) (word g x y)

theorem equivalent (f : Frame) : Like (normalize f) f := by
  refine ⟨canonicalSame _,?_⟩
  intro x y
  exact ((((canonicalSame f.front).join (repeatSame (canonicalSame f.west) x)).join
    (canonicalSame f.middle)).join (repeatSame (canonicalSame f.east) y)).join (canonicalSame f.last)

variable {f g a b : Frame} {live : Bool} {h : Nat}

theorem Like.adjust (e : Like f g) (m i n j : Nat) :
    Like (Duo.adjust f m i n j) (Duo.adjust g m i n j) := by
  refine ⟨e.front,?_⟩
  intro x y
  rw [adjusted,adjusted]
  exact e.layout _ _

theorem Like.tag (e : Like f g) : Like (Duo.tag f) (Duo.tag g) :=
  ⟨(Fold.Same.refl [2]).join e.front,fun x y => (Fold.Same.refl [2]).join (e.layout x y)⟩

theorem samples.replace {s t : Tape} (d : samples live s t f g)
    (i : Like a f) (j : live=true → Like b g) : samples live s t a b := by
  intro x y
  have c := d x y
  refine ⟨(Normal.same (i.layout _ _) s).trans c.1,fun k => ?_⟩
  exact ((i.layout _ _).under s).thenEq (Fold.Same.thenEq (c.2 k) ((j k).layout _ _).flip)

theorem passage.replace (d : passage h live f g)
    (i : Like a f) (j : live=true → Like b g) : passage h live a b := by
  cases h with
  | zero => exact (List.noConfusion d.1)
  | succ h =>
    have k : turn (board (word a 0 0))=turn (board (word f 0 0)) :=
      ((Fold.Same.refl [2]).join (i.layout 0 0)).every 4
    have t : clock (board (word a 0 0)) (h+1)=clock (board (word f 0 0)) (h+1) :=
      by rw [clock,clock,k];rfl
    have z : turns (board (word a 0 0)) (h+1)=turns (board (word f 0 0)) (h+1) := by
      rw [Nat.add_comm,turns.add,turns.add]
      exact congrArg (fun w => turns w h) k
    unfold passage
    dsimp only
    rw [t,z]
    refine ⟨d.1,?_,d.2.2.1,d.2.2.2.replace i.tag (fun e => (j e).tag)⟩
    rw [sameOutput ((Fold.Same.refl [2]).join i.front) d.1]
    exact d.2.1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
