import Rule30.TrackChimeFrostPinSocket

/-! One transient enable bit at each initial post. The local rule
uses two adjacent binary pins to set its data choices on the very
first update. The control is the same for every input of a given
length. After one tick the enable bits have all cleared. -/
namespace Rule30.TrackChime.Frost.Pin
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin)
open Grid (Tile)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Site (p : CTS.Program) := Tile p × Bool

theorem finite (p : CTS.Program) : Fabric.Small (Site p) := by
  letI := Grid.finite p
  infer_instance

variable {p : CTS.Program}

def openPost (l c : Site p) : Tile p :=
  if l.2 then {l.1 with post := fill l.1.bit c.1.bit l.1.post} else l.1

def rule (l c r : Site p) : Site p :=
  (Grid.rule (openPost l c) c.1 r.1,false)

def evolve (x : Int → Site p) : Nat → Int → Site p
  | 0 => x
  | t+1 => fun i => rule (evolve x t (i-1)) (evolve x t i) (evolve x t (i+1))

theorem projection (x : Int → Site p) (t : Nat) (i : Int) :
    (evolve x t i).1.bit=run (fun j => (x j).1.bit) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have b (y z : Site p) : (openPost y z).bit=y.1.bit := by unfold openPost;split <;> rfl
    simp only [evolve,rule,Grid.rule,b,run,Rule30.step,ih]

def quiet (p : CTS.Program) : Site p := (Grid.silent p,false)

theorem quiescent (p : CTS.Program) : rule (quiet p) (quiet p) (quiet p)=quiet p := rfl

variable (p : CTS.Program) (w : Word)

def seed (i : Int) : Site p := (start p w i,(start p w i).post.isSome)

theorem tails (i : Int) (h : i<0 ∨ 2*↑(origin p w)<i) : seed p w i=quiet p := by
  have e : bits p w i=false := by
    rcases h with a|a
    · exact (layout p w).first.2 _ (by omega)
    exact (layout p w).last _ (by omega)
  have g : template p w.length i=Grid.silent p := Grid.tails _ _ _ (by rw [widthZero];exact h)
  simp only [seed,start,g,e]
  rfl

def emptyPost {p : CTS.Program} (s : Tile p) : Tile p := {s with post := none}

theorem common (i : Int) :
    emptyPost (start p w i)=emptyPost (ready p w i) := by
  have y := (startAt p w i).2.1
  simp only [emptyPost,start,template,ready,Grid.seed,y,booted]
  rfl

theorem loaded (i : Int) :
    openPost (seed p w i) (seed p w (i+1))=ready p w i := by
  have b := common p w i
  have e : fill (start p w i).bit (start p w (i+1)).bit (start p w i).post=
      (ready p w i).post := (startAt p w i).1
  have h (a c : Tile p) (d : Bool) (g : emptyPost a=emptyPost c)
      (r : fill a.bit d a.post=c.post) :
      (if a.post.isSome then {a with post := fill a.bit d a.post} else a)=c := by
    cases a with
    | mk b t u v j m =>
      cases c
      cases u <;> simp [emptyPost,fill] at g r ⊢ <;> simp_all
  exact h _ _ _ b e

theorem output (i : Int) :
    (Grid.feed (start p w i).post (start p w i).wires).2=
      (Grid.feed (ready p w i).post (ready p w i).wires).2 := (startAt p w i).2.2

theorem first (i : Int) :
    rule (seed p w (i-1)) (seed p w i) (seed p w (i+1))=
      (Grid.rule (ready p w (i-1)) (ready p w i) (ready p w (i+1)),false) := by
  have e := loaded p w (i-1)
  rw [Int.sub_add_cancel] at e
  have a (x : Int) : (start p w x).reg=(ready p w x).reg := rfl
  have b (x : Int) : (start p w x).letter=(ready p w x).letter :=
    by have z := congrArg Tile.letter (common p w x);exact z
  have c (x : Int) : (start p w x).bit=(ready p w x).bit := rfl
  rw [rule,e]
  simp only [seed,Grid.rule,Grid.store,Grid.deliver,a,b,c,output]

theorem running (t : Nat) (i : Int) :
    evolve (seed p w) (t+1) i=(replay p w (t+1) i,false) := by
  induction t generalizing i with
  | zero => exact first p w i
  | succ t ih =>
    rw [evolve]
    simp only [ih]
    rfl

end Rule30.TrackChime.Frost.Pin
