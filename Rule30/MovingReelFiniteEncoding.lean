import Rule30.MovingReelFiniteTape

/-! One compiler per bank length, common periods for all lengths and all source inputs. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

open Rotor.Front.Pair.Compass (bit)

def background : Period where
  bits := List.ofFn fun j : Fin 101 => bit (-↑j.val)
  positive := by rw [List.length_ofFn];decide

theorem background.read (i : Nat) : background.read i=bit (-↑i) := by
  simp only [Period.read,background,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  apply bit.same
  omega

def source (n : Nat) (v : Bool) := v::List.replicate n false
def edge (n k : Nat) :=
  let a := cut (launch (dock n k) k)
  a-a%101
def cells (n k : Nat) := ((dock n k).bound+(dock n k).head-edge n k).toNat
def patch (n k : Nat) (v : Bool) :=
  List.ofFn fun i : Fin (cells n k) => row n k v (edge n k+1+↑i.val)
def encoding (k : Nat) : Encoding where
  left := background
  right := ⟨[false],by decide⟩
  start w := edge w.tail.length k+1
  data w := patch w.tail.length k (w.headD false)

variable (n k : Nat) (v : Bool)

theorem geometry :
    (encoding k).start (source n v)=edge n k+1 ∧
    ((encoding k).data (source n v)).length=cells n k := by simp [encoding,source,patch]


private theorem assemble (e : Encoding) (w : List Bool) (x : Row) (a b : Int)
    (lo : e.left=background) (hi : e.right=⟨[false],by decide⟩)
    (s : e.start w=a+1) (t : e.data w=List.ofFn fun j : Fin (b-a).toNat => x (a+1+↑j.val))
    (align : a%101=0) (left : ∀i≤a,x i=bit i) (right : ∀i>b,x i=false) :
    e.row w=x := by
  funext i
  rw [Encoding.row,lo,hi,s,t]
  by_cases h : i≤a
  · rw [if_pos (by omega),background.read,left _ h]
    apply bit.same
    omega
  rw [if_neg (by omega)]
  dsimp only
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show a+1+↑(i-(a+1)).toNat=i by omega]
  rename_i g
  rw [List.length_ofFn] at g
  rw [right _ (by omega)]
  simp [Period.read]

theorem installed : (encoding k).row (source n v)=row n k v := by
  apply assemble _ _ _ (edge n k) ((dock n k).bound+(dock n k).head)
    rfl rfl (geometry n k v).1
  · change patch (List.replicate n false).length k v=patch n k v
    rw [List.length_replicate]
  · unfold edge;dsimp only;omega
  · intro i l
    exact fixed _ _ _ _ (by unfold edge at l;dsimp only at l;omega)
  exact support _ _ _

theorem bounds :
    cells n k≤(dock n k).bound.toNat+6*length n k+1100+
      11*launch (dock n k) k := by
  have h : (dock n k).m=length n k := rfl
  unfold cells edge Dock.head Dock.pin dest cut
  dsimp only
  omega

end Finite
end Retry
end Rule30.MovingReel
