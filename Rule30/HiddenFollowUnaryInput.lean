import Rule30.HiddenFollowUnaryRun

/-!
Each operation occupies its own slot. The first read and source
are independent of the entire instruction stream. Programs ending
in repeated hold share one fixed western background.
-/
namespace Rule30.HiddenFollow.Phase.Unary
open HiddenTile
open Loop.Refire (East)

def index (i : Int) := (-2932-i).toNat/4983
def offset (i : Int) := (-2932-i).toNat%4983

def cell (a : Op) (p k : Nat) :=
  if k<3789 then (body a p).testBit (3788-k)
  else (Phase.body true (p+19)).testBit (4982-k)

def load (a b c : Bool) (v : Program) : Row := fun i =>
  if i< -2931 then cell (v (index i)) (16+32*index i) (offset i)
  else Tap.load a b c i

def finite (u : List Op) : Program := fun n => (u[n]?).getD .hold

theorem independent (a b c : Bool) (v w : Program) (i : Int)
    (l : i< -2931) (e : v (index i)=w (index i)) :
    load a b c v i=load a b c w i := by
  rw [load,load,if_pos l,if_pos l,e]

theorem west (a b c : Bool) (u : List Op) (i : Int)
    (l : i< -2931-4983*↑u.length) :
    load a b c (finite u) i=load false false false (finite []) i := by
  have z : u.length≤index i := by unfold index;omega
  rw [load,load,if_pos (by omega),if_pos (by omega),finite,finite,List.getElem?_eq_none z,
    List.getElem?_eq_none (by simp)]

theorem periodic (i : Int) (l : i< -2931) :
    load false false false (finite []) (i-84711)=load false false false (finite []) i := by
  have e : index (i-84711)=index i+17 := by unfold index;omega
  have r : offset (i-84711)=offset i := by unfold offset;omega
  have u : ∀ n, finite [] n=.hold := by intro n;simp [finite]
  rw [load,load,if_pos (by omega),if_pos l,e,r,u,u,cell,cell,body,body,Phase.body,Phase.body,
    show (16+32*(index i+17))%34=(16+32*index i)%34 by omega,
    show (16+32*(index i+17)+19)%34=(16+32*index i+19)%34 by omega]

theorem east (a b c : Bool) (v : Program) (i : Int)
    (l : 44≤i) : load a b c v i=false := by
  rw [load,if_neg (by omega),Tap.east _ _ _ _ l]

theorem installed (a b c : Bool) (v : Program) : Tape (load a b c v) (-2931) 16 v := by
  intro n
  constructor
  · intro i l
    let k : Int := -2931-4983*↑n-3789+↑i
    have e : index k=n := by unfold index k;omega
    have r : offset k=3788-i := by unfold offset k;omega
    rw [load,if_pos (by omega),e,r,cell,if_pos (by omega),show 3788-(3788-i)=i by omega]
  intro i l
  let k : Int := -2931-4983*↑n-3789-1194+↑i
  have e : index k=n := by unfold index k;omega
  have r : offset k=4982-i := by unfold offset k;omega
  rw [load,if_pos (by omega),e,r,cell,if_neg (by omega),show 4982-(4982-i)=i by omega]

theorem loaded (a b c : Bool) (v : Program) :
    East (load a b c v) (-1737) (Bridge.word a b c) ∧
    Ahead (load a b c v) (-1737) 3 v := by
  obtain ⟨h,z⟩ := Tap.loaded a b c
  refine ⟨fun i => ?_,fun i l => ?_,installed a b c v⟩
  · rw [load,if_neg (by omega)]
    exact h i
  rw [load,if_neg (by omega)]
  exact z.head i l

end Rule30.HiddenFollow.Phase.Unary
