import Rule30.TransitStreamPair
import Rule30.Cascade

/-!
At the write tick the entire unread region has evolved exactly
as it would with a blank command. With a sufficiently long gap
one can restore any specified number of cells there literally.
Shorter gaps can carry an encoded continuation instead.
-/
namespace Rule30.Transit.Stream
open Ruler (frame)
open Carrier (ray)

variable {x y : Row} {i : Int} {s : Nat}

theorem Ready.under (h : Ready x i s) (e : ∀ j<port i s, x j=y j) : Ready y i s :=
  ⟨h.pos,(e _ (by unfold port;omega)).symm.trans h.mark,
   fun j lo hi => (e _ hi).symm.trans (h.gap _ lo hi)⟩

theorem Ready.shield (h : Ready x i s) (e : ∀ j<port i s, x j=y j) :
    ∀ j<i, frame x (s+2) j = frame y (s+2) j := by
  have prev (j : Int) (lo : j≤i) : frame x (s+1) j=frame y (s+1) j :=
    light_cone (fun k _ hi => e k (by unfold port;omega))
  have eq (j : Int) (lo : j≤i+1) : frame x (s+1) j=frame y (s+1) j := by
    by_cases q : j=i+1
    · have a (w : Row) : frame w (s+1) j = ray w (s+1) (head i s-1) := by
        rw [frame,Carrier.ray,show head i s-1-↑(s+1)=j+↑(s+1) by unfold head port;omega]
      rw [a,a,h.data.2,(h.under e).data.2,e _ (by unfold port;omega)]
    exact prev _ (by omega)
  intro j hj
  rw [show s+2=s+1+1 by omega,Ruler.add x (s+1),Ruler.add y (s+1)]
  change localRule (frame x (s+1) (j+1-1)) (frame x (s+1) (j+1))
    (frame x (s+1) (j+1+1)) = _
  rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  rfl

theorem Ready.restore (h : Ready x i s) (m : Nat) (t : s+2=2^(m+3)) :
    ∀ j, i-↑m≤j → j<i → frame x (s+2) j = x j := by
  let w : Row := fun j => if j≤i+2 then x j else false
  have same (j : Int) (hi : j<port i s) : x j=w j := by
    by_cases e : j≤i+2
    · simp [w,e]
    simp [w,e,h.gap j (by omega) hi]
  have blank : ∀ j, i+2<j → w j=false := fun j hj => by simp [w,show ¬j≤i+2 by omega]
  intro j lo hi
  have u := Cascade.prefix_period w (i+2) blank (m+3) 0 (i+2-j) (by omega)
  rw [Nat.zero_add,← t,Cascade.frame,Cascade.frame,run,
    show i+2+↑(s+2)-(i+2-j)=j+↑(s+2) by omega,
    show i+2+↑(0:Nat)-(i+2-j)=j by omega] at u
  exact (h.shield same _ hi).trans (u.trans (same _ (by unfold port;omega)).symm)

end Rule30.Transit.Stream
