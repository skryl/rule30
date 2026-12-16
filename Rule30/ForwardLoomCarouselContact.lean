import Rule30.ForwardLoomCarousel

/-! A ten-cell packet crossing the active contact is 515 or 643.
Only bit seven differs. The extra two sites beyond the usual
eight-site phase-zero certificate make the reverse edit possible. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Recurrent (frame frame_add)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join pack pack_bit pack_lt)

def set (x : Row) (v : Bool) : Row := fun j => if j=7 then v else x j
def shell (a : Bool) := if a then 643 else 515

variable {x y : Row} {a b c : Bool} {p : Pair}

theorem tenth : ∀k : Fin 64,
    agree 10 (evolve (join 1 19 327684 (join 1 11 1176 k.val)) 13) 643=true := by
  decide +kernel

theorem extend (h : Held x (load [0] y) 8) : Has (frame x 1) 0 10 643 := by
  have g := safe 0
  change (guard 327684 && true)=true at g
  have r : guard 327684=true := by simpa using g
  have q : Has x (-19) 19 327684 :=
    (Routing.Op.readied (shielded r) (y:=y) h.base).1
  have v : Has x 0 11 1176 := h.word
  let rest (i : Nat) := x (0+↑(11:Nat)+i)
  have tail : Has x (0+↑(11:Nat)) 6 (pack rest 6) := by
    intro i l
    simp [rest,pack_bit,l]
  have z := q.append (v.append tail)
  have u := (z.after 13 (m:=10) (by decide)).replace (by decide)
    (tenth ⟨pack rest 6,pack_lt _ _⟩)
  intro i l
  rw [u _ l,frame,show (-19:Int)+↑(13:Nat)+↑i=0+↑i-6*↑(1:Nat) by omega]

structure Contact (x y : Row) (p : Pair) (a b c : Bool) : Prop where
  held : Held x (load (getBack p) y) (arrive p a b c)
  ready : p=slot b c → Has x 0 10 (shell a)

theorem Contact.read (h : Contact x y p a b c) : x 7=a :=
  (h.held.word 7 (visible p a b c).1).symm.trans (visible p a b c).2

theorem Contact.replace (h : Contact x y (slot b c) a b c) (u : Bool) :
    Contact (set x u) y (slot b c) u b c := by
  have g : Has (set x u) 0 10 (shell u) := by
    intro i l
    have z : ∀a v : Bool,∀k : Fin 10,(shell v).testBit k.val=
        if k.val=7 then v else (shell a).testBit k.val := by decide +kernel
    have e := z a u ⟨i,l⟩
    simp only at e
    simp only [e,h.ready rfl i l,set,show (0:Int)+↑i=7 ↔ i=7 by omega]
  refine ⟨⟨fun j l => ?_,?_⟩,fun _ => g⟩
  · rw [set,if_neg (by omega),h.held.base _ l]
  rw [active]
  cases u
  · exact g
  · exact g.replace (by decide) (by decide)

end Rule30.ForwardLoom.Carousel
