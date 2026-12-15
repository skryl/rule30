import Rule30.ForwardLoomFunnelParse

/-! A single physical challenge on a separate copy. The edited
contact loses all packet parses and the stationary oscillator
continues indefinitely. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry renaming flip → flipCell
open Watched.Control.Seven.Edge.Sound (face beat)

variable (xs : Word)

def row := run (board xs true) (contact xs)
def change := flipCell (row xs) (place xs.length)
def trialRow (y : Row) := (spec xs.length true).changed (shift xs) y
def stable (y : Row) := ∀i,face (trialRow xs y i)=beat i
def reads (y : Row) :=
  ∃ k w,(reader xs true).parse (fun i => y (i+↑(contact xs))) k (packet++w)=true

theorem veto (y : Row) (h : ∀i<place xs.length,y i=row xs i)
    (e : y (place xs.length)=false) : stable xs y :=
  (spec xs.length true).veto (Nat.le_of_lt (fits xs true)) y h e

theorem intact (i : Nat) : trialRow xs (row xs) i=run (board xs true) i := by
  change (if i<contact xs then run (board xs true) i else run (row xs) (i-contact xs))=_
  split
  · rfl
  rw [row,←run_add,Nat.add_sub_of_le (by omega)]

theorem present : reads xs (row xs) ∧ ¬stable xs (row xs) := by
  refine ⟨⟨3*(size xs.length+1),[],(output xs _ _).mpr ⟨rfl,rfl⟩⟩,?_⟩
  intro h
  have a := h (failure xs)
  rw [intact,(signal xs).actual,(signal xs).expected] at a
  contradiction

theorem edited {c : Fast.Clock} {n j t : Nat} {x y : Row} {p : Int}
    (h : c.E+n=launch j packet) (q : c.row n=fun i => x (i+↑t))
    (a : c.tap (j+4)+↑t=p) (b : x p=true) (e : ∀i>p,y i=x i) (l : y p=false) :
    ¬∃k w,c.parse (fun i => y (i+↑t)) k (packet++w)=true := by
  rintro ⟨k,w,g⟩
  have u : ∀i>c.tap (j+4),y (i+↑t)=c.row n i := by
    intro i hi
    rw [q]
    exact e _ (by omega)
  have f := necessary h u g
  rw [q] at f
  change y (c.tap (j+4)+↑t)=x (c.tap (j+4)+↑t) at f
  rw [a,l,b] at f
  contradiction

theorem noParse (y : Row) (e : ∀i>place xs.length,y i=row xs i)
    (l : y (place xs.length)=false) : ¬reads xs y := by
  let n := stamp xs true (size xs.length+1)
  let c := reader xs true
  have h : c.E+n=launch (3*(size xs.length+1)) packet := by
    have g := (Flare.Focus.Path.reaches (active xs)).2
    rw [←stage,generated] at g
    exact g
  apply edited (x:=row xs) h _ (position xs true) (literal xs true) e l
  rw [row,←time]
  rfl

theorem flipped : ¬reads xs (change xs) ∧ stable xs (change xs) := by
  have e (i : Int) (h : i≠place xs.length) : change xs i=row xs i := by
    rw [change,flipCell,Tower.trial,if_neg h]
  have a : change xs (place xs.length)=false := by
    rw [change,flipCell,Tower.trial,if_pos rfl,row,literal];rfl
  exact ⟨noParse xs _ (fun i h => e i (by omega)) a,veto xs _ (fun i h => e i (by omega)) a⟩

end Rule30.ForwardLoom.Funnel
