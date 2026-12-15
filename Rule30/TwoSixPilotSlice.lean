import Rule30.TwoSixPilotCone

/-!
A sparse history parser. Each record address follows from its
label length and the original digit width plus the row number.
A digit field is a function, evaluated only if the checker asks
for that position. Unused digits need never be parsed.
-/
namespace Rule30.Two.Six.Pilot.Cone
open Ray (Label)
open Log (Entry raw valid)

def label (m : Nat) (w : Word) (i : Nat) :=
  Ray.ROM.takeLabel (fun j => decide (w (i+(j+1))≠6)) m

def slice (m : Nat) (w : Word) (i l : Nat) : State (Label m) :=
  let q := label m w i
  ⟨q,fun j => if j<l then w (i+(q.val+1+j)) else 0⟩

def scan (m : Nat) (w : Word) (i l : Nat) : Nat → List (State (Label m))
  | 0 => []
  | t+1 =>
    if w i=6 then
      let a := slice m w i l
      a :: scan m w (i+(a.pc.val+1+l)) (l+1) t
    else []

def Placed (w : Word) (i : Nat) (xs : List Nat) :=
  ∀ j (u : j<xs.length), w (i+j)=xs[j]

variable {m i l : Nat} {w : Word} {xs ys : List Nat} {a : Entry m}

theorem Placed.left (h : Placed w i (xs++ys)) : Placed w i xs := by
  intro j b
  rw [h _ (by rw [List.length_append];omega),List.getElem_append_left b]

theorem Placed.right (h : Placed w i (xs++ys)) : Placed w (i+xs.length) ys := by
  intro j b
  rw [Nat.add_assoc,h _ (by rw [List.length_append];omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem Placed.marker (h : Placed w i (raw a)) (j : Nat) (l : j≤a.1.val) :
    w (i+j)=6 := by
  have f : j<(Log.labels a.1).length := by rw [Log.labels,List.length_replicate];omega
  have g : Placed w i (Log.labels a.1) := Placed.left (ys:=a.2) h
  rw [g _ f];simp only [Log.labels,List.getElem_replicate]

theorem Placed.digit (h : Placed w i (raw a)) (j : Nat) (l : j<a.2.length) :
    w (i+(a.1.val+1+j))=a.2[j] := by
  have z : (Log.labels a.1).length=a.1.val+1 := List.length_replicate
  have g : Placed w (i+(Log.labels a.1).length) a.2 := Placed.right h
  rw [z] at g
  rw [←Nat.add_assoc,g _ l]

theorem Placed.label (h : Placed w i (raw a)) (b : valid a) :
    Cone.label m w i=a.1 := by
  apply Fin.ext
  let f (j : Nat) := decide (w (i+(j+1))≠6)
  let n := Odometer.first f m
  change n=a.1.val
  obtain ⟨_,before,last⟩ := Odometer.first_spec f m
  by_cases u : n<a.1.val
  · have e : n=m := last (by
      change f n=false
      simp only [f,h.marker _ (by omega : n+1≤a.1.val),ne_eq,not_true,decide_false])
    omega
  by_cases u : a.1.val<n
  · have g := before _ u
    have v : a.2[0]'b.1<6 := by
      have t := b.2 0
      rwa [Six.data,List.getElem?_eq_getElem b.1,Option.getD_some] at t
    have x := h.digit 0 b.1
    simp only [Nat.add_zero] at x
    simp only [f,x,decide_eq_true (by omega : a.2[0]'b.1≠6)] at g
    contradiction
  omega

theorem Placed.slice (h : Placed w i (raw a)) (b : valid a) :
    Cone.slice m w i a.2.length=Finite.view a := by
  simp only [Cone.slice,h.label b,Finite.view]
  congr 1
  funext j
  by_cases e : j<a.2.length
  · rw [if_pos e,h.digit j e,Six.data,List.getElem?_eq_getElem e,Option.getD_some]
  rw [if_neg e,Six.data,List.getElem?_eq_none (by omega),Option.getD_none]

theorem Placed.scan (h : Placed w i (raw a)) (b : valid a) (t : Nat) :
    Cone.scan m w i a.2.length (t+1)=
      Finite.view a :: Cone.scan m w (i+(raw a).length) (a.2.length+1) t := by
  have z := h.marker 0 (Nat.zero_le _)
  rw [Nat.add_zero] at z
  simp only [Cone.scan,if_pos z,h.slice b,Finite.view,raw,Log.labels,List.length_append,
    List.length_replicate]

end Rule30.Two.Six.Pilot.Cone
