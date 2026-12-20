import Rule30.GridRevisitVisitQuadPulseBeatShield

/-!
The older counter protects a growing region for other data. Each 96 ticks another 128 moving rays become free, with all existing and future pulse counts preserved. This is a dependence bound on ordinary Rule 30 rows.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle
open Three (East western)
open Ruler (frame)

def room (j : Nat) := 128*j+14
def Patch (x y : Row) (w : Nat) :=
  ∀p : Int, 0<p ∨ p≤ -↑w → y p=x p
def withBits (x : Row) (s : Tape) (w : Nat) :=
  board (Rec.concat s w (drop (western x) w))

variable {x y : Row} {j w d : Nat}

theorem withBits_ok (h : East x 4) (s : Tape) (w : Nat) :
    Patch x (withBits x s w) w ∧ Arithmetic.Agree w (western (withBits x s w)) s := by
  obtain ⟨e,u⟩ := installed (Rec.concat s w (drop (western x) w))
  refine ⟨?_,by rw [withBits,u];exact fun _ l => if_pos l⟩
  intro p l
  rcases l with l|l
  · exact (e p l).trans (h p l).symm
  obtain ⟨q,f⟩ := Nat.exists_eq_add_of_le (by omega : w≤(-p).toNat)
  rw [show p= -↑(w+q:Nat) by omega]
  change western (board _) (w+q)=western x (w+q)
  rw [u,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left];rfl

theorem Patch.cone (h : Patch x y w) {p : Int} (l : p+2*↑d≤ -↑w) :
    frame y d p=frame x d p :=
  light_cone (fun _ _ q => h _ (.inr (by omega)))

theorem Patch.wind (h : Patch x y w) {k : Nat} (e : East x k) : East y k :=
  fun z l => (h z (.inl l)).trans (e z l)

theorem Patch.keep (g : Grows (frame x d) j) (h : Patch x y w)
    (f : East (frame y d) 4) (l : w+2*d≤room j) : Grows (frame y d) j := by
  refine ⟨f,?_,?_⟩
  · intro t q
    have p : t<12*j+11 := by
      rw [List.length_append,List.length_reverse,stack,Field.train_size,
        show (Field.register false).length=11 by rfl] at q
      exact q
    rw [←g.2.1 t q,trit,trit,←Ruler.add,←Ruler.add,
      h.cone (by unfold port;unfold room at l;omega),
      h.cone (by unfold port;unfold room at l;omega)]
  rw [←g.2.2]
  funext k
  exact h.cone (d:=d) (p:= -↑(port j+k:Nat)) (by unfold port;unfold room at l;omega)

theorem Grows.protectedBy (a : Grows x j) (h : Patch x y (room j)) : Grows y j := by
  have f := a
  rw [←Ruler.origin x] at f
  have q := Patch.keep f h (by rw [Ruler.origin];exact h.wind a.1) (by omega)
  rwa [Ruler.origin] at q

theorem Grows.write (a : Grows x j) (s : Tape) :
    let y := withBits x s (room j)
    Arithmetic.Agree (room j) (western y) s ∧ ∀k,Grows (frame y (96*k)) (j+k) := by
  obtain ⟨e,f⟩ := withBits_ok a.1 s (room j)
  exact ⟨f,(a.protectedBy e).after⟩

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
