import Rule30.CompassPerchQuiet

/-!
If the first bit of a 632-cell wall interval is complemented,
both raw words occur. One ends where the other begins. With the
unaltered bit neither word occurs in the same window. No other
part of the row enters the comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Ruler (frame)

def Edge (x : Row) (d j : Int) (b : Bool) : Prop :=
  ∀ i, j≤i → i≤j+631 → x i=(wall d i ^^ (b && decide (i=j)))

def Joint (x : Row) (j : Int) := ∃ t≤308, cross (frame x t) j=true
def Spatial (x : Row) (j : Int) := ∃ t≤313, across (frame x t) j=true
def Temporal (x : Row) (j : Int) := ∃ t≤308, down (frame x t) (j+5)=true

theorem both {x : Row} {j : Int} (g : Joint x j) : Spatial x j ∧ Temporal x j := by
  obtain ⟨t,h,a⟩ := g
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
  refine ⟨⟨t+5,by omega,?_⟩,t,h,v⟩
  rw [Ruler.add]
  simpa only [across,frame,Int.add_assoc,show (5:Int)+1=1+5 by decide,
    show (5:Int)+2=2+5 by decide,show (5:Int)+3=3+5 by decide,
    show (5:Int)+4=4+5 by decide] using u

namespace Edge
variable {x : Row} {d j : Int}

theorem on (a : Edge x d j true) : Joint x j := by
  let y : Row := fun i => wall d i ^^ decide (i=j)
  have h : Rightmost y (wall d) j := by
    constructor
    · simp [y]
    intro i l
    simp [y,show i≠j by omega]
  obtain ⟨n,v,z⟩ := align d j
  let t := 2*n
  have g := Ruler.front h t
  rw [show frame (wall d) t=wall (d+29*↑n) from advance ..] at g
  refine ⟨t,by unfold t;omega,?_⟩
  rw [show cross (frame x t) j=cross (frame y t) j by
    apply confined
    intro i lo hi
    apply light_cone
    intro k r s
    have e := a k (by omega) (by unfold t at *;omega)
    simpa only [Bool.true_and] using e]
  rw [←coupler]
  refine (confined (y:=exampleRow) ?_).trans signal
  intro i lo hi
  rw [translate,exampleRow,←z,←moved]
  by_cases v : i=0
  · rw [v,Int.add_zero,translate,Int.add_zero,decide_eq_true rfl,Bool.xor_true]
    exact Bool.eq_not_of_ne g.1
  rw [translate,decide_eq_false v,Bool.xor_false]
  exact g.2 _ (by omega)

theorem off (a : Edge x d j false) : ¬Spatial x j ∧ ¬Temporal x j := by
  have h (t : Nat) (l : t≤313) (i : Int) (u : j≤i) (v : i≤j+5) :
      frame x t i=frame (wall d) t i := by
    apply light_cone
    intro k lo hi
    simpa using a k (by omega) (by omega)
  constructor
  · rintro ⟨t,r,g⟩
    have f := (quiet d j t).1
    rw [across] at g f
    repeat' rw [h t r _ (by omega) (by omega)] at g
    exact Bool.false_ne_true (f.symm.trans g)
  rintro ⟨t,r,g⟩
  have f := (quiet d (j+5) t).2
  have e (u : Nat) (b : u≤5) :
      run (frame x t) u (j+5)=run (frame (wall d) t) u (j+5) := by
    have w := h (t+u) (by omega) (j+5-↑u) (by omega) (by omega)
    rwa [Ruler.add,Ruler.add,frame,frame,Int.sub_add_cancel] at w
  rw [down] at g f
  rw [h t (by omega) _ (by omega) (by omega),e 1 (by decide),e 2 (by decide),
    e 3 (by decide),e 4 (by decide),e 5 (by decide)] at g
  exact Bool.false_ne_true (f.symm.trans g)

theorem exact {b : Bool} (a : Edge x d j b) :
    (Joint x j ↔ b=true) ∧ (Spatial x j ↔ b=true) ∧ (Temporal x j ↔ b=true) := by
  cases b
  · have h := a.off
    have n : ¬Joint x j := fun z => h.1 (both z).1
    simp [h.1,h.2,n]
  have g := both a.on
  simp [a.on,g.1,g.2]
end Edge

end Rule30.Rotor.Front.Pair.Compass.Perch
