import Rule30.CompassGrowthCounterRaceShortenBranch

/-!
For distant inputs even the adjacent cell is unnecessary.
The carrier and its two lower columns can be analysed before
the initial comparison using the fixed exterior of the
comparison-only seed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
open Queue.Flare (bit)

variable {p k y t : Nat} {z w : Row} {j : Int}

def isolated (p k : Nat) := tip p k+2*↑(Cancel.meet p)<Cancel.start p

theorem far (p j : Nat) (h : p<j) : isolated p (short j) := by
  unfold isolated tip ray visit short small Cancel.start Cancel.meet base;omega

theorem ahead (p y : Nat) (l : tip p y<j) : row p y j=Cancel.seed p p j := by
  by_cases e : row p y=Cancel.seed p p
  · rw [e]
  have b (i : Int) (g : 0<i) : row p y i=Cancel.seed p p i := by
    simp [row,board,Cancel.seed,show ¬i<0 by omega]
  obtain ⟨u,f⟩ := exists_rightmost e b
  by_cases h : u<j
  · exact f.2 j h
  apply False.elim
  apply (f.after (Cancel.meet p)).1
  by_cases q : u+↑(Cancel.meet p)<6
  · rw [exposed _ _ (Nat.le_refl _) (by unfold Cancel.meet visit;omega) (by omega) q,
      higher _ _ _ (by unfold tip at l;omega),Cancel.medium]
    have a := Cancel.bottom (Nat.le_refl p) (j:=u+↑(Cancel.meet p)) (by omega)
    rw [observed,Cancel.target,Growth.replace,if_neg (by omega)] at a
    exact a.symm
  rw [row,Cascade.shield _ _ _ (by omega) (by omega)]

theorem coneUndo (l : ∀ i,j<i → i≤j+2*↑t → z i=w i)
    (v : run z t (j+↑t)=run w t (j+↑t)) : z j=w j := by
  by_cases e : z j=w j
  · exact e
  have g : Rightmost (Growth.replace w j (z j)) w j :=
    ⟨by rw [Growth.replace,if_pos rfl];exact e,fun _ _ => by rw [Growth.replace,if_neg (by omega)]⟩
  apply False.elim
  apply (g.after t).1
  rw [←v]
  apply light_cone
  intro i a b
  rw [Growth.replace]
  split
  · rename_i f;rw [f]
  exact (l _ (by omega) (by omega)).symm

theorem carrier (p k : Nat) (a : isolated p k) (b : tip p k≤j)
    (g : j≤tip p k+2*↑(Cancel.meet p)) :
    row p k j=source p (2+k) j := by
  have f (i : Int) (l : tip p k<i) (u : i≤tip p k+2*↑(Cancel.meet p)) :
      row p k i=source p (2+k) i := by
    rw [ahead p k l,Cancel.outside _ _ _ (by unfold isolated at a;omega),
      source,Growth.replace,if_neg (by unfold tip at l;omega),
      Growth.replace,if_neg (by unfold tip at l;omega)]
  by_cases h : tip p k<j
  · exact f _ h g
  have e : j=tip p k := by omega
  subst j
  apply coneUndo (t:=Cancel.meet p) f
  exact exposed _ _ (Nat.le_refl _) (by unfold visit Cancel.meet;omega) (by omega)
    (by unfold tip ray visit Cancel.meet;omega)

theorem innerZero (a : isolated p k) : row p k (tip p k-1)=false := by
  have h : row p k (tip p k-1)=source p (2+k) (tip p k-1) := by
    apply coneUndo (t:=Cancel.meet p)
    · exact fun _ _ _ => carrier _ _ a (by omega) (by omega)
    exact exposed _ _ (Nat.le_refl _) (by unfold visit Cancel.meet;omega) (by omega)
      (by unfold tip ray visit Cancel.meet;omega)
  rw [h,tip,source,Growth.replace,if_pos rfl]

def toggle (p y k : Nat) := Growth.replace (row p y) (tip p k) (!(row p y (tip p k)))

theorem exactly (a : isolated p k) (h : k<y) (q : k%13=6) :
    cut p y k=toggle p y k := by
  have e : row p y (tip p k-1)=false := by
    rw [ahead _ _ (by unfold tip ray visit;omega),Cancel.outside _ _ _
      (by unfold isolated at a;omega),ether,Queue.Flare.same (j:=76)
      (by unfold tip ray visit base;omega)]
    decide +kernel
  funext i
  rw [cut,toggle,Growth.replace]
  by_cases u : i=tip p k
  · subst i
    rw [if_pos (by omega),if_pos rfl]
    exact (by decide : ∀ a b : Bool,a≠b → a=(!b)) _ _ (initial p h).1
  rw [if_neg u]
  by_cases g : i=tip p k-1
  · subst i;rw [if_pos (by omega),innerZero a,e]
  rw [if_neg (by omega)]

theorem initialBit (p j r : Nat) (h : p<j) :
    Trace p (short j) (toggle p (long j r) (short j)) := by
  have f : short j<long j r := by unfold short long small;omega
  rw [←exactly (far p j h) f (by unfold short small;omega)]
  exact twoCells p f (by unfold short small;omega) (cold _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
