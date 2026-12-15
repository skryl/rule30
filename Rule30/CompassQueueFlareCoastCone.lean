import Rule30.CompassQueueFlareCoastProof

/-! A pair of rays on the Flare plate forces an eastern cone.
Its time interval loses 28 ticks at the beginning and 23
at the end for every step toward the east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Ruler (frame)

def Pair (x : Row) (r p : Int) (A B : Nat) :=
  ∀ t, A≤t → t≤B →
    frame x t (r-2)=bit (p+40*↑t-2) ∧ frame x t (r-1)=bit (p+40*↑t-1)

variable {x : Row} {r p : Int} {A B : Nat}

theorem Pair.extend (a : Pair x r p A B) (t : Nat) (l : A+28≤t) (g : t+23≤B) :
    frame x t r=bit (p+40*↑t) :=
  Line.extend (M:=flare) a flareCover t l g

theorem Pair.cone (a : Pair x r p A B) (k t : Nat) (l : A+28*k≤t) (g : t+23*k≤B) :
    frame x t (r-1+↑k)=bit (p-1+↑k+40*↑t) := by
  have z := Line.cone (M:=flare) a flareCover k t l g
  dsimp only [flare] at z
  rw [Int.one_mul] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
