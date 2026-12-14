import Rule30.TransitPanelHandoff

/-!
The upper suffix can be held fixed while the four working sites of
the lower panel take arbitrary initial values at any designated
handoff. Set just four cells of the original row. No later action
is required.
-/
namespace Rule30.Transit.Panel
open Ruler
open Center (Edge)
open Front (Rays)

def put (x : Row) (j : Int) (t : Nat) (b : Bool) : Row := fun k =>
  if k=j then x j ^^ (frame x t j ^^ b) else x k

theorem put.same (x : Row) (j : Int) (t : Nat) (b : Bool) :
    Matches (put x j t b) x j := fun k u => if_neg (by omega)

theorem put.value (x : Row) (j : Int) (t : Nat) (b : Bool) :
    frame (put x j t b) t j=b := by
  have h := (same x j t b).polar t
  rw [show put x j t b j=(x j ^^ (frame x t j ^^ b)) by simp [put]] at h
  exact (show ∀ a b c d : Bool, (a ^^ b)=(c ^^ (b ^^ d) ^^ c) → a=d by decide) _ _ _ _ h

def fill (x : Row) (j : Int) (t : Nat) (s : Cells) :=
  put (put (put (put x j t s.a) (j-1) t s.b) (j-2) t s.c) (j-3) t s.d

theorem fill.support (x : Row) (j : Int) (t : Nat) (s : Cells) (k : Int)
    (u : k<j-3 ∨ j<k) : fill x j t s k=x k := by
  simp [fill,put,show k≠j-3 by omega,show k≠j-2 by omega,
    show k≠j-1 by omega,show k≠j by omega]

theorem fill.value (x : Row) (j : Int) (t : Nat) (s : Cells) :
    cells (frame (fill x j t s) t) j=s := by
  let u := put x j t s.a
  let v := put u (j-1) t s.b
  let w := put v (j-2) t s.c
  have a := (put.same u (j-1) t s.b).time t
  have b := (put.same v (j-2) t s.c).time t
  have c := (put.same w (j-3) t s.d).time t
  change cells (frame (put w (j-3) t s.d) t) j=s
  rw [cells,c j (by omega),c (j-1) (by omega),c (j-2) (by omega),
    b j (by omega),b (j-1) (by omega),a j (by omega)]
  simp only [fill,w,v,u,put.value]

namespace Bridge

variable (v : Bridge) (g k : Program) (n : Nat) (s : Cells)
def start : Row := fill v.x v.j (v.receive g k n) s

theorem install :
    let y := v.start g k n s
    v.Ready y ∧ (∀ i<v.j-3, y i=v.x i) ∧
    frame y (v.send g n) v.j=s.a ∧ cells (frame y (v.receive g k n)) v.j=s := by
  have h : v.Ready (v.start g k n s) := fun _ u => fill.support _ _ _ _ _ (.inr u)
  have eq : cells (frame (v.start g k n s) (v.receive g k n)) v.j=s := fill.value _ _ _ _
  refine ⟨h,fun _ u => fill.support _ _ _ _ _ (.inl u),?_,eq⟩
  dsimp only
  rw [← h.handoff g k n]
  exact congrArg Cells.a eq

variable {x : Row} {a j : Int} {p : Nat} {r : Nat → Int}

def At (v : Bridge) (x : Row) (j : Int) (p : Nat) := v.x=x ∧ v.j=j ∧ v.p=p

theorem build (e : Edge x a) (f : Far a (j+3)) (h : Matches (frame x p) x j) (hp : 0<p) :
    ∃ v : Bridge, v.At x j p := by
  obtain ⟨u,s,b⟩ := place e f (fun k l => h k (by omega)) hp
  obtain ⟨w,t,c⟩ := place e (by unfold Far at *;omega : Far a j) h hp
  exact ⟨⟨x,a,j,p,u,w,s,t,b,c⟩,rfl,rfl,rfl⟩

theorem address (e : Edge x a) (h : Rays x p r) (i : Nat) (f : Far a (r i+3)) :
    ∃ v : Bridge, v.At x (r i) (p*2^i) := by
  apply build e f (h i).2
  have z := (h i).1
  apply Classical.byContradiction
  intro k
  rw [show p*2^i=0 by omega,origin] at z
  contradiction

theorem unbounded (e : Edge x a) (h : Rays x p r) (u : Nat) :
    ∃ i, ∃ v : Bridge, u≤i ∧ v.At x (r i) (p*2^i) := by
  let i := u+(r 0-a+1410051).toNat
  have f : Far a (r i+3) := by have := h.upper i;unfold Far;unfold i at *;omega
  obtain ⟨v,z⟩ := address e h i f
  exact ⟨i,v,by unfold i;omega,z⟩

end Bridge
end Rule30.Transit.Panel
