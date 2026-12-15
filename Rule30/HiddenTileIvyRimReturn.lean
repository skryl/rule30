import Rule30.HiddenTileIvyRimSwitch

/-! The returning marker after a single neighboring edit. The new
contact carries slot 2 and all cells below it retain the old controls. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Ruler (frame)
open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)
open Routing.Op (LeftEq)

def arrived (x : Row) := view (frame (resumed x) 170092) (rail 16999-242)
def terminal (x : Row) := frame (arrived x) 168

variable {x y : Row} {u : Nat} {j : Int}

theorem early (g : Corridor x 16999 3) (a : u<170110)
    (d : rail 16999-2≤j) (e : j<rail 16999+4) :
    frame (resumed x) u j=stock (163+u) j := by
  obtain ⟨_,w,h,z⟩ := g
  rw [Ruler.same (sameResume z) _ _ d]
  exact secure (lane h) 17011 u a j (by unfold rail at e;omega)

theorem late (g : Corridor x 16999 3) (d : rail 16999-2≤j) (e : j≤rail 16999+5) :
    frame (resumed x) 170110 j=(if j=rail 16999+4 then false else stock (163+170110) j) := by
  obtain ⟨_,w,h,z⟩ := g
  rw [Ruler.same (sameResume z) _ _ d]
  exact reached ((lane h).right 17011).1 j (by unfold rail at e;omega)

theorem preserved (g : Corridor x 16999 3) (l : u≤170092) :
    ∀j,j<rail 16999 → frame (resumed x) u j=frame x (77+u) j := by
  induction u with
  | zero =>
    intro i h
    rw [Ruler.origin,Nat.add_zero,unchanged _ (by unfold rail at h;omega)]
  | succ t ih =>
    intro i h
    by_cases p : i<rail 16999-2
    · rw [←Nat.add_assoc 77 t 1,Ruler.add (resumed x),Ruler.add x (77+t),Rotor.tick,Rotor.tick,ih (by omega) _ (by omega),
        ih (by omega) _ (by omega),ih (by omega) _ (by omega)]
    rw [early g (by omega) (by omega) (by omega),
      g.fence (by unfold date;omega) (by omega) h,←Nat.add_assoc 86 77]

private theorem decode : ∀r : Fin 6,
    (if r.val=4 then false else bit (93+11*↑(18:Nat)+r.val))=(35:Nat).testBit r.val := by
  decide +kernel

theorem contact (g : Corridor x 16999 3) : Contact (arrived x) 2 := by
  constructor
  · intro t l i d e
    change t<18 at l
    rw [arrived,frameView,←Ruler.add,early g (by omega) (by omega) (by omega),stock]
    exact bit.same (by unfold rail;omega)
  intro r l
  change r<6 at l
  change frame (arrived x) 18 (242+↑r)=(35:Nat).testBit r
  rw [arrived,frameView,←Ruler.add,show 170092+18=170110 by decide,
    late g (by omega) (by omega),stock,
    bit.same (j:=93+11*↑(18:Nat)+↑r) (by unfold rail;omega)]
  simp only [show rail 16999-242+(242+↑r)=rail 16999+4 ↔ r=4 by omega]
  exact decode ⟨r,l⟩

theorem intact (g : Corridor x 16999 3) (l : j<242) :
    arrived x j=sample x 16999 j := by
  rw [arrived,sample,view,view,preserved g (by decide) _ (by omega),show 77+170092=date 16999 by decide]

theorem restored (g : Launched x 16999 3 y) :
    LeftEq (terminal x) y ∧ Packet.Has (terminal x) 0 18 (release 2) := by
  have a : Set (arrived x) 2 := by
    refine ⟨contact g.free,?_⟩
    intro k l
    rw [intact g.free (by omega)]
    exact g.set.2 k l
  refine ⟨a.lower ?_,a.exposed⟩
  intro i h
  rw [intact g.free (by omega),g.prepared _ (by omega),panel,if_pos h]

end Rule30.HiddenTile.Ivy.Rim
