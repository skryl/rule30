import Rule30.CompassGrowthCounterRaceSoloChoice

/-!
Changing two adjacent initial cells can move the previously
installed Y-zero forward. The shorter reference supplies
only the two replacement bits. The other cells, including
the entire X field, come from the longer board.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
open Queue.Flare (bit)

def row (p y : Nat) := board p p (plan y)
def tip (p k : Nat) := ray p (2+k)
def cut (p y k : Nat) : Row := fun i =>
  if tip p k-1≤i ∧ i≤tip p k then row p k i else row p y i

def Covers (p k : Nat) (z : Row) :=
  ∀ (t : Nat) (i : Int),tip p k-1+↑t≤i → run z t i=run (row p k) t i

variable {p k y t : Nat} {j : Int} {z : Row}

theorem exposed (p y : Nat) (l : Cancel.meet p≤t) (u : t≤visit p (2+y))
    (a : tip p y-1+↑t≤j) (b : j<6) :
    run (row p y) t j=run (source p (2+y)) t j := by
  have g := (Sum.start p y).stage.ready
  have w := (g.mount (by omega)).above (k:=t-Cancel.meet p) (j:=j)
    (by unfold gap finish;unfold tip ray at a;omega)
  have e := g.ideal.low (k:=t-Cancel.meet p) (by omega) j b
  rw [←run_add,Nat.add_sub_of_le l] at w
  rw [Nat.add_sub_of_le l] at e
  rw [row,w,e,Feedback.boundary _ _ a]

theorem firstDifference (p : Nat) (h : k<y) :
    Rightmost (run (row p k) (Cancel.meet p)) (run (row p y) (Cancel.meet p))
      (tip p k+↑(Cancel.meet p)) := by
  have f : tip p y<tip p k := by unfold tip ray visit;omega
  have g : Cancel.meet p≤visit p (2+k) := by unfold Cancel.meet visit;omega
  have q : Cancel.meet p≤visit p (2+y) := by unfold Cancel.meet visit;omega
  have d : tip p k+↑(Cancel.meet p)<6 := by unfold tip ray;omega
  constructor
  · rw [exposed _ _ (Nat.le_refl _) g (by omega) d,
      exposed _ _ (Nat.le_refl _) q (by omega) d,tip,outer,
      higher _ _ _ (by unfold tip at f;omega),periodic]
    rw [show index p (2+k) (Cancel.meet p)+1=
      12+39*↑(Cancel.meet p)+(ray p (2+k)+↑(Cancel.meet p)) by unfold index;omega]
    simp
  intro i l
  by_cases u : i<6
  · rw [exposed _ _ (Nat.le_refl _) g (by omega) u,
      exposed _ _ (Nat.le_refl _) q (by omega) u,
      higher _ _ _ l,higher _ _ _ (by unfold tip at f l;omega)]
  rw [row,row,Cascade.shield _ _ _ (by omega) (by omega),
    Cascade.shield _ _ _ (by omega) (by omega)]

theorem initial (p : Nat) (h : k<y) :
    Rightmost (row p k) (row p y) (tip p k) := by
  have f := firstDifference p h
  have g : row p k≠row p y := by intro e;rw [e] at f;exact f.1 rfl
  obtain ⟨i,t⟩ := exists_rightmost (r:=0) g (fun j b => by
    simp [row,board,show ¬j<0 by omega])
  have l := (t.after _).unique f
  rwa [show tip p k=i by omega]

theorem outside (p y k : Nat) (l : j<tip p k-1 ∨ tip p k<j) :
    cut p y k j=row p y j := by rw [cut,if_neg (by omega)]

theorem difference (p : Nat) (h : k<y) :
    Rightmost (cut p y k) (row p y) (tip p k) := by
  refine ⟨?_,fun _ l => outside _ _ _ (.inr l)⟩
  rw [cut,if_pos (by omega)]
  exact (initial p h).1

theorem covers (p : Nat) (h : k<y) : Covers p k (cut p y k) := by
  intro t i l
  apply light_cone
  intro j u _
  rw [cut]
  split
  · rfl
  exact ((initial p h).2 j (by omega)).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
