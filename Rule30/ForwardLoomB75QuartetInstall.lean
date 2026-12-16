import Rule30.ForwardLoomB75QuartetSupply

namespace Rule30.ForwardLoom.B75.Quartet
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

theorem closure {x y : Row} {T : Nat} (p : 0<T)
    (l : LeftEq x y) (u : LeftEq (run x T) y) :
    ∃a d,0<d ∧ Exterior y a d := by
  have c : ∀j : Int,j≤ -1-↑T → right x T j=right x 0 (j+↑T) := by
    intro j hj
    rw [right,right,run,Int.natCast_zero,Int.add_zero]
    exact (u _ (by omega)).trans (l (j+↑T) (by omega)).symm
  have h := determines p (t:=T) (s:=0) (by omega) c
  obtain ⟨a,d,b,unused,w⟩ := h.repeats
  clear unused
  refine ⟨T+a,d,b,?_⟩
  intro k
  rw [show (-1:Int)-↑(T+a+k+d)= -1-↑(T+a+k)-↑d by omega]
  have e := w (-1-↑(T+a+k)) (by omega)
  exact (l (-1-↑(T+a+k)-↑d) (by omega)).symm.trans
    (e.trans (l (-1-↑(T+a+k)) (by omega)))

theorem exterior : ∃a d,0<d ∧ Exterior (stock 0) a d := by
  let x := place (stock 0) (packet 0)
  have g : Base x 0 0 := placed _ _
  have p := (g.after 35).base
  rw [show stock 35=stock 0 from stockPeriod 0] at p
  exact closure (T:=524288*35) (by decide) g.base p

def install (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => stock 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data _ := List.ofFn fun i : Fin (a+11) =>
    if i.val<a then stock 0 (-↑a+↑i.val) else (data (packet 0)).testBit (i.val-a)

theorem stationary : ∃e : Encoding,Base (e.row []) 0 0 := by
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

end Rule30.ForwardLoom.B75.Quartet
