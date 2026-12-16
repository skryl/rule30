import Rule30.WatchHeadCanalLandingRecord

/-! Two calibrated ranks per slot. A low on the first means a one.
A high on the first and low on the second means absence, when the
expected and earlier slots are zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
namespace Pattern
open Fast (Clock)
open Compass.Pulse (Word)
variable (q : Clock) (v : Word) (p n : Nat)

def size := 3*p+48*(n+1)
def panel := finite q v p (size p n)
def rank (i : Nat) := 3*(p+16*i)

theorem calibrated {i : Nat} (l : i≤n) (r : Nat) (b : r<16) :
    lights (panel q v p n) (rank p i) r v := by
  have g (j : Nat) (a : rank p i≤j) (e : j<rank p i+48) :
      (panel q v p n).row (Queue.launch (rank p i) v) ((panel q v p n).tap (j+1))=true := by
    have h := tuned q v p (show j<size p n by unfold size;unfold rank at *;omega)
    rw [Tuned,anchor,show 3*p+48*((j-3*p)/48)=rank p i by unfold rank at *;omega] at h
    exact h
  exact ⟨g _ (by omega) (by omega),g _ (by omega) (by omega)⟩

theorem exact {i : Nat} (l : i≤n) (b : v.length<16) (u : Word) :
    (∀r<16,lights (panel q v p n) (rank p i) r u) ↔ u=v := by
  constructor
  · intro h
    exact suffix _ _ [] u v (by simpa using b) h (calibrated q v p n l)
  rintro rfl
  exact calibrated _ _ _ _ l

def zeros (r : Nat) : Word := List.replicate r false

theorem atZero {r : Nat} {a : Word} (l : lights q (rank p n) r (zeros r++false::a)) :
    head q (rank p n) r (zeros r)=true ∧ guard q (rank p n) r (zeros r)=false := by
  have h := payload q (rank p n) (zeros r) (false::a)
  have g := zero q (rank p n) (zeros r) a
  rw [show (zeros r).length=r by simp [zeros],l.1,show high (false::a)=false from rfl,
    Bool.xor_false] at h
  rw [show (zeros r).length=r by simp [zeros],l.2] at g
  replace g := g.symm
  rw [Bool.not_eq_true'] at g
  exact ⟨h.symm,g⟩

theorem alphabet {r : Nat} {a : Word}
    (l : lights q (rank p n) r (zeros r++false::a)) (w : Word) :
    let x := zeros r++w
    (head q (rank p n) r x=false ↔ w.head?=some true) ∧
    (lights q (rank p n) r x ↔ w.head?=some false) ∧
    ((head q (rank p n) r x=true ∧ guard q (rank p n) r x=false) ↔ w=[]) := by
  obtain ⟨h,g⟩ := atZero q p n l
  have e := payload q (rank p n) (zeros r) w
  rw [show (zeros r).length=r by simp [zeros],h] at e
  cases w with
  | nil => simp [lights,h,g]
  | cons c w =>
    cases c with
    | false =>
      have u := zero q (rank p n) (zeros r) w
      rw [show (zeros r).length=r by simp [zeros],g] at u
      simp [lights,e,u,high]
    | true => simp [lights,e,high]

end Pattern
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
