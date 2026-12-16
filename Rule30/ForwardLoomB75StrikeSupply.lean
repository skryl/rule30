import Rule30.ForwardLoomB75StrikeProgram

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)

theorem Base.early {x : Row} {m : Slot} (g : Base x m) {t : Nat} (h : t<19) :
    ¬alarm.fires (run x t) :=
  fun a => stop (s:=19) g.contact.blank (confirms a) (by omega) (by omega)

set_option maxHeartbeats 1000000 in
theorem exterior : ∃a d,0<d ∧ Exterior stock a d := by
  let z := place stock (packet 0)
  have g : Base z 0 := placed _ _
  have c : ∀j : Int,j≤ -524289 → right z 524288 j=right z 0 (j+↑(524288:Nat)) := by
    intro j hj
    rw [right,right,run,Int.natCast_zero,Int.add_zero]
    have e := g.pass.base (j+↑(524288:Nat)) (by omega)
    exact e.trans (g.base (j+↑(524288:Nat)) (by omega)).symm
  have h := determines (d:=524288) (by omega) (t:=524288) (s:=0) (by omega) c
  obtain ⟨a,d,l,unused,w⟩ := h.repeats
  clear unused
  refine ⟨524288+a,d,l,?_⟩
  intro k
  rw [show (-1:Int)-↑(524288+a+k+d)= -1-↑(524288+a+k)-↑d by omega]
  have e := w (-1-↑(524288+a+k)) (by omega)
  exact (g.base (-1-↑(524288+a+k)-↑d) (by omega)).symm.trans
    (e.trans (g.base (-1-↑(524288+a+k)) (by omega)))

def install (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => stock (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data _ := List.ofFn fun i : Fin (a+11) =>
    if i.val<a then stock (-↑a+↑i.val) else (data (packet 0)).testBit (i.val-a)

theorem stationary : ∃e : Encoding,Base (e.row []) 0 := by
  obtain ⟨a,d,l,e⟩ := exterior
  refine ⟨install a d l,?_,?_⟩
  · intro i hi
    rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · rename_i g
      simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  intro i hi
  have u : width (packet 0)≤11 := by decide
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑i:Int)- -↑a).toNat-a=i by omega]

end Rule30.ForwardLoom.B75.Strike
