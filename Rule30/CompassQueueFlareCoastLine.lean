import Rule30.CompassQueueFlareCoastCheck

/-! The local certificate can be iterated for the same two
moving rays. The slopes depend only on the certificate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Center.Reverse (word)
open Ruler (frame)

def Cover (M : Plate) (L R : Nat) :=
  ∀ i : Fin M.period,Bad M i.val 1 L R (!M.read (↑i.val)).toNat

variable {M : Plate} {L R : Nat} {x : Row} {r p : Int} {A B : Nat}

theorem Line.extend (a : Line M x r p A B) (c : Cover M L R) (t : Nat)
    (l : A+L≤t) (g : t+R≤B) :
    frame x t r=M.read (p+M.drift*↑t) := by
  have h := c ⟨M.phase (p+M.drift*↑t),M.inRange _⟩ x r p A B t a l g rfl
  dsimp only at h
  rw [M.centre,word,word] at h
  cases s : frame x t r <;> cases u : M.read (p+M.drift*↑t) <;>
    first | rfl | rw [s,u] at h;contradiction

theorem Line.translate (a : Line M x r p A B) (c : Cover M L R)
    (k : Nat) (e : R*k≤B) :
    Line M x (r+↑k) (p+M.east*↑k) (A+L*k) (B-R*k) := by
  induction k with
  | zero => simpa using a
  | succ k ih =>
    rw [Nat.mul_succ] at e
    have h := ih (by omega)
    intro t l g
    rw [Nat.mul_succ] at l g
    constructor
    · rw [show r+↑(k+1:Nat)-2=r+↑k-1 by omega,(h t (by omega) (by omega)).2,
        Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
      congr 1
      omega
    rw [show r+↑(k+1:Nat)-1=r+↑k by omega,h.extend c t (by omega) (by omega),
      Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    congr 1
    omega

theorem Line.cone (a : Line M x r p A B) (c : Cover M L R) (k t : Nat)
    (l : A+L*k≤t) (g : t+R*k≤B) :
    frame x t (r-1+↑k)=M.read (p-M.east+M.east*↑k+M.drift*↑t) := by
  rw [show r-1+↑k=r+↑k-1 by omega,(a.translate c k (by omega) t l (by omega)).2]
  congr 1
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
