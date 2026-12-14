import Rule30.TransitAdmissible

/-!
The gate constructions below preserve the residue of the duration
modulo 2^m on a strip of width m. The inverse of one tick can always
be implemented by the other 2^m - 1 ticks of a cycle.
-/
namespace Rule30.Controlled.Exact
open Arithmetic

structure Balanced (f : Transform) where
  program : Program f
  duration : ∀ m, 2^m ∣ (program.word m).length

variable {i j : Nat} {p q r : Test} {f g : Transform}

def Balanced.as (a : Balanced f) (e : ∀ x, f x = g x) : Balanced g :=
  ⟨a.program.as e,a.duration⟩

def Balanced.thenDo (a : Balanced f) (b : Balanced g) : Balanced (g ∘ f) :=
  ⟨a.program.thenDo b.program,fun m => by
    simp only [Program.thenDo,List.length_append]
    exact Nat.dvd_add (a.duration m) (b.duration m)⟩

def Balanced.through (a : Balanced f) (e : ∀ x, root (f x) = g (root x)) :
    Balanced g :=
  ⟨a.program.through e,fun m => by
    simp only [Program.through,Program.as,Program.thenDo,reverse,base,signal,
      List.length_append,List.length_replicate,List.length_singleton]
    have pos : 0 < 2^m := by exact Nat.pow_pos (by decide)
    rw [show 2^m-1+(a.program.word m).length+1=2^m+(a.program.word m).length by omega]
    exact Nat.dvd_add (Nat.dvd_refl _) (a.duration _)⟩

def idleGate (i : Nat) : Balanced (gate i (fun _ => false)) :=
  ⟨idle.as (by intro x;funext j;simp [gate,put]),fun m => Nat.dvd_zero _⟩

def Balanced.test (a : Balanced (gate i p)) (e : ∀ x, p x = q x) :
    Balanced (gate i q) := a.as (fun x => by simp [gate,e])

theorem Balanced.small (a : Balanced (gate i p)) : Small i p := by
  intro x y e
  have r := a.program.lawful x y i e
  simp only [gate,put_here] at r
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = (a ^^ c) →
    b=d by decide) _ _ _ _ r

def Balanced.sum (a : Balanced (gate i p)) (b : Balanced (gate i q)) :
    Balanced (gate i (plus p q)) :=
  ⟨Controlled.plus a.program b.program b.small (fun _ => rfl),
    (a.thenDo b).duration⟩

def Balanced.difference (a : Balanced (gate i p)) (b : Balanced (gate j q))
    (lt : i < j) (e : ∀ x, (q (put x i (p x)) ^^ q x) = r x) : Balanced (gate j r) :=
  ⟨Controlled.difference a.program b.program lt a.small b.small e,
    (((a.thenDo b).thenDo a).thenDo b).duration⟩

def firstNot : Balanced (gate 0 unit) :=
  ⟨rootX,fun m => by
    simp only [rootX,Program.afterRoot,Program.as,Program.thenDo,reverse,
      signal,List.length_append,List.length_replicate,List.length_singleton]
    have pos : 0 < 2^m := by exact Nat.pow_pos (by decide)
    rw [show 2^m-1+1=2^m by omega]
    exact Nat.dvd_refl _⟩

def secondNeg : Balanced (gate 1 (fun x => !(bit 0 x))) :=
  ⟨rootNeg,fun m => by
    have e := firstNot.duration m
    change 2^m ∣ (rootX.word m).length at e
    simp only [rootNeg,Program.afterRoot,Program.as,Program.thenDo,reverse,
      signal,List.length_append,List.length_replicate,List.length_singleton]
    have pos : 0 < 2^m := by exact Nat.pow_pos (by decide)
    rw [← Nat.add_assoc,show 2^m-1+1=2^m by omega]
    exact Nat.dvd_add (Nat.dvd_refl _) e⟩

def secondNot : Balanced (gate 1 unit) :=
  firstNot.difference secondNeg (by decide) (by simp [bit,unit])

def secondCopy : Balanced (gate 1 (bit 0)) :=
  (secondNeg.sum secondNot).test (by simp [plus,unit])

def first (f : Test) (h : Admissible 0 f) : Balanced (gate 0 f) :=
  if p : f (fun _ => false) = true then
    firstNot.test (fun x => by rw [h.small x (fun _ => false) (by intro _ lt;omega),p];rfl)
  else
    (idleGate 0).test (fun x => by
      rw [h.small x (fun _ => false) (by intro _ lt;omega),Bool.eq_false_iff.mpr p])

def second (f : Test) (h : Admissible 1 f) : Balanced (gate 1 f) :=
  let a := f (fun _ => false)
  let b := f (fun _ => true)
  let r : Balanced (gate 1 (fun x => if x 0 then b else a)) :=
    if e : a = true then
      if d : b = true then secondNot.test (fun x => by simp [unit,e,d])
      else secondNeg.test (fun x => by simp [bit,e,Bool.eq_false_iff.mpr d])
    else if d : b = true then secondCopy.test (fun x => by simp [bit,Bool.eq_false_iff.mpr e,d])
      else (idleGate 1).test (fun x => by simp [Bool.eq_false_iff.mpr e,Bool.eq_false_iff.mpr d])
  r.test (fun x => by
    have q := h.small (fun _ => x 0) x (fun j hj => by rw [show j=0 by omega])
    cases u : x 0 <;> rw [u] at q <;> exact q)

end Rule30.Controlled.Exact
