import Rule30.TwoSixRailSight

/-!
An early checker can stop on the first physically seen halt label.
No digit or end marker of its record need be checked. The same
backward cone validates the claimed path to that label.
-/
namespace Rule30.Two.Six.Rail.Early
open Ray (Table Label)
open Log (Entry valid history)
open Pilot.Cone (label slice Placed Near)

def scan {m : Nat} (p : Table m) (w : Word) (i l : Nat) :
    Nat → List (State (Label m))
  | 0 => []
  | t+1 =>
    if w i=6 then
      let a := slice m w i l
      if p a.pc=.halt ∨ 6≤a.data 0 then [a]
      else a :: scan p w (i+(a.pc.val+1+l)) (l+1) t
    else []

def route {m : Nat} (p : Table m) (w : Word) (i : Nat) (a : Entry m) : Nat → Prop
  | 0 => w i=6 ∧ label m w i=a.1
  | n+1 => Placed w i (Log.raw a) ∧ route p w (i+(Log.raw a).length) (Finite.step p a) n

variable {m n i t : Nat} {w : Word} {a : Entry m} {p : Table m}

theorem complete (h : route p w i a n) (l : n<t) (g : valid a)
    (e : Finite.stopped p (iterateSource (Finite.step p) a n)) :
    ∃ b xs k, scan p w i a.2.length t=b::xs ∧ Pilot.Cone.check p b xs=some k ∧
      Near k (Finite.view a) b := by
  induction n generalizing t a i with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      have f : p (slice m w i a.2.length).pc=.halt := by
        simp only [slice,h.2];exact e
      refine ⟨slice m w i a.2.length,[],0,?_,?_,?_⟩
      · rw [scan,if_pos h.1,if_pos (Or.inl f)]
      · rw [Pilot.Cone.check,if_pos f]
      exact ⟨h.2.symm,by intro j b;omega⟩
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨u,v⟩ := h
      have b := u.marker 0 (Nat.zero_le _)
      rw [Nat.add_zero] at b
      rw [scan,if_pos b,u.slice g]
      by_cases r : p (Finite.view a).pc=.halt
      · rw [if_pos (Or.inl r)]
        exact ⟨_,[],0,rfl,by rw [Pilot.Cone.check,if_pos r],Near.refl _ _⟩
      rw [if_neg (not_or.mpr ⟨r,Nat.not_le_of_lt (show (Finite.view a).data 0<6 from g.2 0)⟩)]
      obtain ⟨q,xs,k,z,f,d⟩ := ih v (show n<t by omega) (g.step p) e
      have len : (Finite.step p a).2.length=a.2.length+1 := by
        simp only [Finite.step,Six.length]
      rw [len] at z
      have addr : (Finite.view a).pc.val+1+a.2.length=(Log.raw a).length := by
        simp only [Finite.view,Log.raw,Log.labels,List.length_append,List.length_replicate]
      rw [addr,z]
      refine ⟨_,q::xs,Pilot.Cone.need p (Finite.view a) k,rfl,?_,Near.refl _ _⟩
      rw [Pilot.Cone.check,f]
      rw [Finite.tick] at d
      simp only [(Pilot.Cone.agrees_iff ..).mpr d,if_true]

theorem history_route (h : Placed w i (history p a n)) (g : valid a) :
    route p w i a n := by
  induction n generalizing a i with
  | zero =>
    rw [history] at h
    exact ⟨h.marker 0 (Nat.zero_le _),h.label g⟩
  | succ n ih =>
    rw [Pilot.Cone.history_cons] at h
    exact ⟨h.left,ih h.right (g.step _)⟩

theorem extend (h : Placed w i (history p a n))
    (endAt : w (i+(history p a n).length)=6 ∧
      label m w (i+(history p a n).length)=(iterateSource (Finite.step p) a (n+1)).1) :
    route p w i a (n+1) := by
  induction n generalizing a i with
  | zero => exact ⟨h,endAt⟩
  | succ n ih =>
    rw [Pilot.Cone.history_cons] at h endAt
    rw [List.length_append,←Nat.add_assoc] at endAt
    exact ⟨h.left,ih h.right endAt⟩

end Rule30.Two.Six.Rail.Early
