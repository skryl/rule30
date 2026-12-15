import Rule30.DoubleTapeQuadLens

/-!
Measure a burst in physical coordinates. The western agreement
interval retreats at speed one as the observation time increases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Lens
open Ruler Routing.Op Watch Two.Feedback
set_option Elab.async false

def Signal (x : Row) (t d : Nat) :=
  ∃ q y, Burst y q ∧ Fits y (-75) 8 175 ∧
    ∀ j≥-(cells d:Int)-2,run x t (j-d)=y j

variable {x y z : Row} {q : State} {f : Map} {j : Int} {t u d n : Nat}

theorem wave (h : Impact d x y q) (lo : 195≤d) : Burst (shield d x) q := by
  refine ⟨h.low,?_,h.lane⟩
  exact signal h lo 7 (by decide)

theorem emit (h : Impact d (Five.Guarded.after x t (t+d)) y q) (lo : 195≤d) :
    Signal x t d := by
  refine ⟨q,_,wave h lo,signal h lo,?_⟩
  intro j k
  rw [shield,if_neg (by omega),Five.Guarded.after,shift,frame]
  congr 1
  omega

theorem table_signal (a : Site x f q) : Signal x 572 195 := by
  obtain ⟨v,d,w,s⟩ := a.complete
  obtain ⟨r,z,b,h,g⟩ := emit (t:=572) (aperture d w) (by decide)
  refine ⟨r,z,b,h,?_⟩
  intro j k
  have p := Ruler.same s 572 (j-195-572) (by unfold cells at k;omega)
  rw [frame,frame,show j-195-572+↑(572:Nat)=j-195 by omega] at p
  exact p.trans (g _ k)

theorem Signal.shift (h : Signal (run x u) t d) : Signal x (u+t) d := by
  obtain ⟨r,z,b,s,g⟩ := h
  exact ⟨r,z,b,s,by rw [run_add];exact g⟩

theorem Signal.fresh (h : Signal x t d) (lo : 195≤d) :
    ¬Stripe (run x t) (-75-d) 8 := by
  obtain ⟨_,_,_,b,g⟩ := h
  refine reject (a:=175) ?_ (by decide +kernel)
  intro i hi
  rw [show (-75:Int)-d+i= -75+i-d by omega,g _ (by unfold cells;omega),b _ hi]

theorem lower (h : Burst x q) (t : Nat) (hi : j≤ -150) (room : j≤ -160 ∨ 88≤t) :
    run x t j=stock t (j-↑t) := by
  have w (s : State) : wait s≤88 ∧ 645≤place s ∧ 50≤wait s+place s-620 :=
    by decide +revert +kernel
  obtain ⟨a,b,c⟩ := w q
  by_cases l : wait q≤t
  · exact clipped (a:=(t-wait q)/10+1) h l (by omega) (by omega)
  have z : run x t j=run (stock 0) t j :=
    light_cone (fun _ _ _ => h.west _ (by omega))
  rw [z,←Nat.zero_add t]
  have v := phase 0 t
  rw [Nat.zero_add] at v ⊢
  rw [←v,frame,Int.sub_add_cancel]

theorem project (g : ∀ k≥-(cells d:Int)-2,run x t (k-d)=y k)
    (lo : -(cells d:Int)-2+u≤j+d) :
    run x (t+u) j=run y u (j+d) := by
  have s : ∀ k≥-(cells d:Int)-2,shift (run x t) (-↑d) k=y k := g
  have w := Ruler.same s u (j+d-u) (by omega)
  rw [move,shift,frame,frame,show j+↑d-u+ -↑d+u=j by omega,
    Int.sub_add_cancel,←run_add] at w
  exact w

theorem Signal.stripe (h : Signal x t d) (le : t≤u)
    (lo : -(cells d:Int)-2+↑(u-t:Nat)≤j+d)
    (hi : j+n+d≤ -150) (room : j+n+d≤ -160 ∨ t+88≤u) :
    Stripe (run x u) j n := by
  obtain ⟨q,y,b,_,g⟩ := h
  refine ⟨95+(j+d-↑(u-t:Nat))+11*↑(u-t:Nat),?_⟩
  intro i v
  have w := project (u:=u-t) (j:=j+i) g (by omega)
  rw [Nat.add_sub_of_le le] at w
  rw [w,lower b _ (by omega) (by omega),stock]
  exact bit.same (by omega)

theorem Signal.clear (h : Signal x t d) (le : t+88≤u) (size : d≤675)
    (lt : -(cells d:Int)-2+↑(u-t:Nat)≤ -838+d) : ¬sensor.fires (run x u) :=
  fun f => unusual f (h.stripe (by omega) lt (by omega) (Or.inr le))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Lens
