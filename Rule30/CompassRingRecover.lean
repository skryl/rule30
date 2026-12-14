import Rule30.CompassRingMeter

/-!
Read any Ring tape serially without an input-length parameter.
The two comparison bits for a proposed continuation are determined
by the prefix already read. A trial with n rounds sees only two
initial samples and at most two further samples per round.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
open Pulse (Word)

def scan (z : Trace) (p : Word) (c : Option Bool) : Nat → Option Word
  | 0 => if c.isSome then none else some p
  | n+1 => match c with
    | none => some p
    | some b => scan z (p++[b]) (successor z p b) n

def recover (z : Trace) (n : Nat) := scan z [] (head z) n

theorem suffix (p v : Word) (n : Nat) :
    scan (read (p++v)) p v.head? n=if v.length≤n then some (p++v) else none := by
  induction n generalizing p v with
  | zero => cases v <;> simp [scan]
  | succ n ih =>
    cases v with
    | nil => simp [scan]
    | cons b v =>
      have h := ih (p++[b]) v
      rw [List.append_assoc,List.singleton_append] at h
      simp only [scan,List.head?_cons,following,List.length_cons,Nat.succ_le_succ_iff,h]

theorem result (w : Word) (n : Nat) :
    recover (read w) n=if w.length≤n then some w else none := by
  rw [recover,first]
  exact suffix [] w n

theorem doneReading (w : Word) (n : Nat) (v : Word) :
    recover (read w) n=some v ↔ w=v ∧ w.length≤n := by
  rw [result]
  split <;> simp_all
  rintro rfl
  assumption

/-- Equal finite comparison samples force the same outcome at this
stage, regardless of every other sample of the two columns. -/
theorem finiteRead {z y : Trace} {n : Nat} (a : z 0=y 0) (b : z 1=y 1)
    (h : ∀ j<n, ∀ c, z (date j c)=y (date j c)) : recover z n=recover y n := by
  have next (p : Word) (b : Bool) (l : p.length<n) : successor z p b=successor y p b := by
    simp only [successor,compareAt,h _ l]
  have u (k : Nat) (p : Word) (c : Option Bool) (l : p.length+k≤n) :
      scan z p c k=scan y p c k := by
    induction k generalizing p c with
    | zero => rfl
    | succ k ih =>
      cases c with
      | none => rfl
      | some b =>
        simp only [scan,next p b (by omega)]
        exact ih _ _ (by simp;omega)
  rw [recover,recover,show head z=head y by rw [head,head,a,b]]
  exact u _ _ _ (by simp)

theorem injective {u v : Word} (h : read u=read v) : u=v := by
  have a := (doneReading u u.length u).mpr ⟨rfl,Nat.le_refl _⟩
  rw [h] at a
  exact ((doneReading v _ _).mp a).1.symm

theorem localRead {z : Trace} {w : Word}
    (h : ∀ j≤date w.length true, z j=read w j) :
    recover z w.length=some w := by
  have same (j : Nat) (l : j<w.length) (b : Bool) :
      z (date j b)=read w (date j b) := by
    apply h
    apply Nat.le_of_lt
    apply order
    cases b <;> simp [band] <;> omega
  have a := dates w.length
  have u := finiteRead (h 0 (by omega)) (h 1 (by omega)) same
  rw [u,result,if_pos (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
