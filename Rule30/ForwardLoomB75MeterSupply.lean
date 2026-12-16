import Rule30.ForwardLoomB75MeterProgram

namespace Rule30.ForwardLoom.B75.Meter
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

def prefixRows : Nat → Row
  | 0 => fun _ => false
  | n+1 => block (prefixRows n)

def stock : Row := fun j =>
  if j<0 then prefixRows ((-j).toNat/524288+1) j else false

theorem stablePrefix (u v : Nat) (j : Int) (l : j<0)
    (a : -j≤524288*↑u) (b : -j≤524288*↑v) :
    prefixRows u j=prefixRows v j := by
  induction u generalizing v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [prefixRows,prefixRows]
      apply blockSame l
      intro k p q
      exact ih _ k q (by omega) (by omega)

theorem fixed : LeftEq stock (block stock) := by
  intro i hi
  rw [stock,if_pos hi,prefixRows]
  apply blockSame hi
  intro k l q
  rw [stock,if_pos q]
  exact stablePrefix _ _ _ q (by omega) (by omega)

def Ready (x : Row) (m : Slot) := Held x stock (phase m)

variable {x : Row} {m : Slot}

theorem Ready.installed (g : Ready x m) : Held x (block stock) (phase m) :=
  ⟨g.base.trans fixed,g.word⟩

theorem Ready.after (g : Ready x m) (pulse : Bool) :
    Ready (run (setPin x pulse) 524288) (tick pulse m) :=
  blockHeld (y:=stock) (m:=m) g.installed pulse

theorem Ready.next (g : Ready x m) : Ready (run x 524288) (tick false m) :=
  blockQuiet (y:=stock) (m:=m) g.installed

theorem Ready.pins (g : Ready x m) :
    x (-3)=true ∧ setPin x false=x ∧ ∀j : Int,j≠ -3 → setPin x true j=x j := by
  let z := batch (List.replicate 4 327684) (payload 0 (guide middle (last stock)))
  have e : inline x z (phase m) := g.installed
  exact ⟨native e,quiet e,fun _ h => if_neg h⟩

set_option maxHeartbeats 1000000 in
theorem exterior : ∃a d,0<d ∧ Exterior stock a d := by
  let z := place stock (phase 0)
  have g : Ready z 0 := placed _ _
  have c : ∀j : Int,j≤ -524289 → right z 524288 j=right z 0 (j+↑(524288:Nat)) := by
    intro j hj
    rw [right,right,run,Int.natCast_zero,Int.add_zero]
    have e := g.next.base (j+↑(524288:Nat)) (by omega)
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
    if i.val<a then stock (-↑a+↑i.val) else (data (phase 0)).testBit (i.val-a)

theorem stationary : ∃e : Encoding,Ready (e.row []) 0 := by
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
  have u : width (phase 0)≤11 := by decide
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑i:Int)- -↑a).toNat-a=i by omega]

end Rule30.ForwardLoom.B75.Meter
