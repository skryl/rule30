import Rule30.HiddenTileElmRelease

/-! A miss leaves the entire distant west on stock. An occupied
launch sends a westward marker and a five-site word absent from
every spatial or temporal phase of the undisturbed field. -/
namespace Rule30.HiddenTile.Elm
open Fir (view)
open Rotor.Front.Pair.Compass (bit stock)
open Ruler (frame)

def detector : Detector := ⟨0,[false,false,true,false,false],by decide⟩
def distance (k : Nat) : Int := -25-6*↑k
def travel (k : Nat) := 55+41*k

variable {x : Row} {i j : Int} {k t : Nat}

theorem pattern : detector.fires x ↔ ∀ i : Fin 5,x i.val=(4:Nat).testBit i.val := by
  have w : ∀i : Fin 5,detector.pattern.get i=(4:Nat).testBit i.val := by decide +kernel
  constructor
  · intro h i
    rw [←w]
    have a := h i
    change x (0+↑i.val)=_ at a
    rwa [Int.zero_add] at a
  intro h i
  show x (0+↑i.val)=_
  rw [Int.zero_add,h ⟨i.val,i.isLt⟩]
  exact (w i).symm

theorem silent {p : Int} (g : ∀i : Fin 5, x i.val=bit (p+↑i.val)) :
    ¬detector.fires x := by
  intro z
  have f : ∀ q : Fin 101, ¬∀i : Fin 5,bit (↑q.val+↑i.val)=(4:Nat).testBit i.val := by
    decide +kernel
  apply f ⟨(p%101).toNat,by omega⟩
  intro i
  dsimp only
  rw [bit.same (j:=p+↑i.val) (by omega),←g]
  exact pattern.mp z i

theorem Sent.safe (g : Sent x false) (h : i< -72) (t : Nat) :
    run x t i=bit (81+i+10*↑t) := by
  by_cases e : t<54
  · have w : run x t i=run (stock 63) t i := by
      apply light_cone
      intro u _ b
      rw [g.1 _ (by omega),wall,if_pos (by omega)]
    have q := congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase 63 t) (i-↑t)
    rw [frame,Int.sub_add_cancel] at q
    rw [w,q,stock]
    exact bit.same (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have a := Ash.corridor g.right (i:=i-↑(54+u:Nat)) (r:=u) (by omega)
  rw [←Ruler.add,frame,Int.sub_add_cancel,stock] at a
  exact a.trans (bit.same (by omega))

theorem Sent.hit (g : Sent x true) (k : Nat) : detector.fires (view (run x (travel k)) (distance k)) := by
  have a := (g.left.left k).1.2.1.1
  rw [←Ruler.add] at a
  rw [pattern]
  intro i
  have z := a (6+i.val) (by change _<25;omega)
  rw [frame,show (-86:Int)-47*↑k+↑(6+i.val:Nat)+↑(55+41*k:Nat)=distance k+↑i.val by
    unfold distance;omega] at z
  exact z.trans ((by decide +kernel : ∀u : Fin 5,(20123965:Nat).testBit (6+u.val)=
    (4:Nat).testBit u.val) i)

theorem Sent.broken (g : Sent x true) (k : Nat) :
    run x (travel k) (distance k)≠bit (81+distance k+10*↑(travel k)) := by
  have a := pattern.mp (g.hit k) ⟨0,by decide⟩
  dsimp only at a
  rw [view,Int.natCast_zero,Int.add_zero] at a
  rw [a,bit.same (j:=0) (by unfold distance travel;omega)]
  decide

end Rule30.HiddenTile.Elm
