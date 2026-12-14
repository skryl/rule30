import Rule30.CompassProbeFeedback

/-!
For a prescribed launch, address and operation, the old target
and an arbitrarily long following word can be set independently.
This is a finite input compiler. No later intervention is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler
open Arithmetic (Tape Agree iterate)
open Odometer (blank)

def load (n k : Nat) (v : Tape) := word (undo n k v) k

theorem load.read (n k : Nat) (v : Tape) :
    Agree k (mask (launch (code.row (load n k v)) n)) v := by
  rw [fetched]
  have a : Agree k (input (load n k v)) (undo n k v) := by
    intro i hi
    rw [input,List.getElem?_eq_getElem (by simp [load,word];omega)]
    simp [load,word]
  have g := ((view.law 32).power n).preserve a
  have b : Agree k (iterate step n (undo n k v)) v := by
    rw [undo,← Arithmetic.iterate_add,Nat.add_comm,Arithmetic.iterate_add]
    exact previous v n k
  exact fun i hi => (g i hi).trans (b i hi)

def request (d r : Nat) (old : Bool) (w : List Bool) : Tape := fun i =>
  if i<d then false else if i=d then true else
  let raw :=
    if i=d+1 then (if r=2 then label d else !label d)
    else if i=d+r then old
    else if i=d+2 then (if r=3 then mode (loc d) else !mode (loc d))
    else input w (i-(d+r+1))
  label i ^^ raw

def setup (n d r : Nat) (old : Bool) (w : List Bool) :=
  load n (d+r+1+w.length) (request d r old w)

theorem prepare (n d r : Nat) (old : Bool) (w : List Bool) (lo : 2≤r) (hi : r≤4) :
    let x := code.row (setup n d r old w)
    Pass x n d (d+r) ∧ start x n (d+r)=old ∧
    (∀ i<w.length, start x n (d+r+1+i)=input w i) := by
  let x := code.row (setup n d r old w)
  let y := launch x n
  have a : Agree (d+r+1+w.length) (mask y) (request d r old w) := load.read n _ _
  have ready : Ready y := by
    apply launch.ready (x:=x)
    unfold x
    rw [encoded]
    exact put.ready _
  have g : Lead y d := by
    have b : Agree d (mask y) blank := by
      intro i l
      rw [a _ (by omega),request,if_pos l]
      rfl
    have h : mask y d=true := by rw [a _ (by omega),request,if_neg (by omega),if_pos rfl]
    have q := frontAt b h
    rwa [ready.whole] at q
  have get (i : Nat) (l : d<i) (u : i<d+r+1+w.length) :
      y (loc i)=(if i=d+1 then (if r=2 then label d else !label d)
        else if i=d+r then old
        else if i=d+2 then (if r=3 then mode (loc d) else !mode (loc d))
        else input w (i-(d+r+1))) := by
    rw [← ready.whole,put.at,a _ u,request,if_neg (by omega),if_neg (by omega)]
    exact (show ∀ i j : Bool, (i ^^ (i ^^ j))=j by decide) _ _
  have q : target y d=d+r := by
    have e := get (d+1) (by omega) (by omega)
    rw [if_pos rfl,loc.add] at e
    have f := get (d+2) (by omega) (by omega)
    rw [if_neg (by omega),if_pos (show d+2=d+2 from rfl),loc.add] at f
    rw [target,offset,g.mark,show y (loc d-1)=_ from e,show y (loc d-2)=_ from f]
    unfold route label
    rcases (show r=2 ∨ r=3 ∨ r=4 by omega) with h|h|h <;> rw [h] <;>
      simp [show d+2≠d+3 by omega,show d+2≠d+4 by omega]
  have p : Pass x n d (target y d) := g.pass
  rw [q] at p
  refine ⟨p,?_,?_⟩
  · rw [initial]
    exact (get (d+r) (by omega) (by omega)).trans (by rw [if_neg (by omega),if_pos rfl])
  intro i l
  rw [initial]
  exact (get (d+r+1+i) (by omega) (by omega)).trans (by
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      show d+r+1+i-(d+r+1)=i by omega])

end Rule30.Rotor.Front.Pair.Compass.Probe
