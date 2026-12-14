import Rule30.WatchHeadSplitEdit

/-!
The low word and direction are recoverable from the first k+1 taps
at every launch. Changing only a completed direction write gives the
opposite direction at all later launches, preserving the low word.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)

variable (e : Train)

def readDirection (k : Nat) (x : Row) := decide (readHigh e k 1 x=1)

theorem reading (k n : Nat) :
    readLow e k (e.install n) = low k n ∧
    readDirection e k (e.install n) = direction k n := by
  have a := decoded e k n 1
  exact ⟨a.1,by rw [readDirection,a.2];rfl⟩

/-- The value uses only rays at and above this tap. -/
theorem sufficient {k : Nat} {x y : Row} (h : ∀ i≥e.ray k, x i=y i)
    (w : Nat) (l : w≤k+1) : e.valueAt x w=e.valueAt y w := by
  have v (m : Nat) (b : m≤k+1) : e.count x m=e.count y m := by
    unfold Train.count
    induction m with
    | zero => rfl
    | succ m ih =>
      have a : e.ray k ≤ e.ray m := by
        by_cases u : k=m
        · rw [u];exact Int.le_refl _
        have d := e.increasing (show m<k by omega)
        unfold Train.ray
        omega
      have r : e.memory x (e.clock.tap m) = e.memory y (e.clock.tap m) := by
        rw [Train.memory,Train.memory,show e.site-1-(e.clock.tap m:Int)=e.ray m by
          unfold Train.ray Train.distance;omega]
        exact h _ a
      rw [Odometer.Clock.decode,Odometer.Clock.decode,r,ih (by omega)]
  rw [Train.valueAt,Train.valueAt,v w l]

theorem compatible {k : Nat} {x y : Row} (h : ∀ i≥e.ray k, x i=y i) :
    readLow e k x=readLow e k y ∧ readDirection e k x=readDirection e k y := by
  simp only [readLow,readDirection,readHigh,sufficient e h k (by omega),
    sufficient e h (k+1) (by omega),and_self]

theorem shifted {k n : Nat} (z : low k n=0) {y : Row} (h : keepAbove e k n y)
    (d : y (e.ray k)=(!direction k n)) :
    ∀ i≥e.ray k, y i = frame (e.install (n+size k)) (e.duration k) i := by
  have b := active e k n z
  have z' := (reverse k n).1.trans z
  have c := active e k (n+size k) z'
  intro i hi
  by_cases u : i=e.ray k
  · have q := (first e k (n+size k) z').2.2.1
    rw [(reverse k n).2] at q
    rw [u,d]
    exact q.symm
  rw [h i (by omega)]
  exact Ruler.same (a:=e.ray k+1)
    (fun j hj => (b j (by omega)).trans (c j (by omega)).symm) _ i (by omega)

theorem shifted_launch {k n : Nat} (z : low k n=0) {y : Row} (h : keepAbove e k n y)
    (d : y (e.ray k)=(!direction k n)) {m t : Nat} (l : e.duration k+t=e.period*m) :
    ∀ i≥e.ray k, frame y t i = e.install (n+m+size k) i := by
  intro i hi
  have a := Ruler.same (shifted e z h d) t i hi
  rwa [←Ruler.add,l,e.forever,show n+size k+m=n+m+size k by omega] at a

/-- This works through any number of later gates, even if lower data
were arbitrary at the comparison time. -/
theorem opposite {k n : Nat} (z : low k n=0) {y : Row} (h : keepAbove e k n y)
    (d : y (e.ray k)=(!direction k n)) {m t : Nat} (l : e.duration k+t=e.period*m) :
    readLow e k (frame y t)=low k (n+m) ∧
    readDirection e k (frame y t)=(!direction k (n+m)) := by
  have a := compatible e (shifted_launch e z h d l)
  have q := reading e k (n+m+size k)
  rw [q.1,q.2,(reverse k (n+m)).1,(reverse k (n+m)).2] at a
  exact a

end Rule30.HeadSplit
