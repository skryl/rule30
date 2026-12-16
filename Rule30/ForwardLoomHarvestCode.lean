import Rule30.ForwardLoomHarvestScript

namespace Rule30.ForwardLoom.Harvest
open Seam Cycle

def listing (w : Word) : Word :=
  List.ofFn fun i : Fin (Live.size (blocks w)+11) =>
    Harvest.input w (Live.boundary (blocks w)+i.val)

def code : Encoding where
  left := Live.wall
  right := ⟨[false],by decide⟩
  start w := Live.boundary (blocks w)
  data := listing

theorem installed (w : Word) : Harvest.code.row w=Harvest.input w := by
  let n := blocks w
  rw [Harvest.code]
  funext i
  rw [Encoding.row]
  dsimp only
  by_cases l : i<Live.boundary n
  · rw [if_pos l]
    obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by unfold Live.boundary at l;omega⟩
    have g : Live.size n≤j := by unfold Live.boundary at l;omega
    rw [show (Live.boundary (blocks w)- -↑j-1).toNat=j-Live.size n by
      change (Live.boundary n- -↑j-1).toNat=_;unfold Live.boundary;omega,Live.wallRead n j g,
      Harvest.input,Harvest.scan,lane,Recall.line,Watched.Control.left]
    exact (fixed (Harvest.full w) j g).symm
  rw [if_neg l]
  by_cases e : (i-Live.boundary n).toNat<(listing w).length
  · rw [dif_pos e]
    simp only [listing,List.get_eq_getElem,List.getElem_ofFn]
    rw [show Live.boundary (blocks w)+↑(i-Live.boundary (blocks w)).toNat=i by
      change Live.boundary n+↑(i-Live.boundary n).toNat=i;omega]
  rw [dif_neg e]
  simp only [listing,List.length_ofFn] at e
  change ¬(i-Live.boundary n).toNat<Live.size n+11 at e
  unfold Live.boundary at e
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  have h : Harvest.seed (Harvest.full w)<2^j :=
    Nat.lt_of_lt_of_le (show Harvest.seed (Harvest.full w)<2^11 by
      unfold Harvest.seed;split <;> decide) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Harvest.input,Harvest.scan,lane,Recall.line,Watched.Control.right,Nat.testBit_lt_two_pow h]
  simp [Period.read]

end Rule30.ForwardLoom.Harvest
