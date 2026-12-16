import Rule30.ForwardLoomParcelInput

namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

def blocks (w : Word) := w.length+5
def listing (b : Bool) (w : Word) : Word :=
  List.ofFn fun i : Fin (Live.size (blocks w)+11) =>
    Parcel.input b w (Live.boundary (blocks w)+i.val)

def code : Encoding where
  left := Live.wall
  right := ⟨[false],by decide⟩
  start w := Live.boundary (blocks w.tail)
  data w := listing (w.head?.getD false) w.tail

theorem fixed (b : Bool) (w : Word) :
    Live.Fixed (Recall.pre (script b w) Live.supply) (blocks w) := by
  let t := transfer b (Harvest.orientation w)
  have e : t.length=162 := sizeTransfer _ _
  have f : (t.take 54).length=54 := by rw [List.length_take,e];decide
  have g : ((t.drop 54).take 54).length=54 := by rw [List.length_take,List.length_drop,e];decide
  have l : ((t.drop 54).drop 54).length=54 := by rw [List.length_drop,List.length_drop,e]
  have k := (((Harvest.fixed w).next _ l).next _ g).next _ f
  rw [←Recall.append,←Recall.append,List.append_assoc,List.take_append_drop,List.take_append_drop] at k
  rw [script,Recall.append]
  exact k

theorem installed (b : Bool) (w : Word) :
    Parcel.code.row (b::w)=Parcel.input b w := by
  let n := blocks w
  rw [Parcel.code]
  funext i
  rw [Encoding.row]
  dsimp only [List.tail_cons,List.head?_cons,Option.getD_some]
  by_cases l : i<Live.boundary n
  · rw [if_pos l]
    obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by unfold Live.boundary at l;omega⟩
    have g : Live.size n≤j := by unfold Live.boundary at l;omega
    rw [show (Live.boundary (blocks w)- -↑j-1).toNat=j-Live.size n by
      change (Live.boundary n- -↑j-1).toNat=_;unfold Live.boundary;omega,Live.wallRead n j g,
      Parcel.input,Harvest.lane,Recall.line,Watched.Control.left]
    exact (fixed b w j g).symm
  rw [if_neg l]
  by_cases e : (i-Live.boundary n).toNat<(listing b w).length
  · rw [dif_pos e]
    simp only [listing,List.get_eq_getElem,List.getElem_ofFn]
    rw [show Live.boundary (blocks w)+↑(i-Live.boundary (blocks w)).toNat=i by
      change Live.boundary n+↑(i-Live.boundary n).toNat=i;omega]
  rw [dif_neg e]
  simp only [listing,List.length_ofFn] at e
  change ¬(i-Live.boundary n).toNat<Live.size n+11 at e
  unfold Live.boundary at e
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  have h : Parcel.initial<2^j :=
    Nat.lt_of_lt_of_le (show Parcel.initial<2^11 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Parcel.input,Harvest.lane,Recall.line,Watched.Control.right,Nat.testBit_lt_two_pow h]
  simp [Period.read]

end Rule30.ForwardLoom.Parcel
