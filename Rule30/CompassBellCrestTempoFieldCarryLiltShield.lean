import Rule30.CompassBellCrestTempoFieldCarryLiltInvert

/-! The sensor lies below all Field operations. It agrees throughout their
execution even after either or both diagnostic changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Rule30.HiddenTile.Pine.Stream (putSame)
open Routing.Op (Pins LeftEq)
open Rule30.HiddenTile.Fir (view)

def bank (x : Row) := Recur.mount (Oak.drive.make x)
def exercise (x : Row) (a e f : Bool) (t : Nat) :=
  if t<delay a then run (Carry.first x (-1182) e) t
  else run (Carry.next x (-1182) a e f) (t-delay a)

variable {x y v w : Row} {a b e f : Bool} {t n : Nat}

theorem known (x y : Row) : Pins (Oak.drive.make x) 8970 (Oak.drive.make y) := by
  let u (z : Row) := fun i => if i<0 then Oak.drive.make z i else true
  have g (z : Row) : Recur.Guard (u z) (Oak.drive.make z) false :=
    ⟨fun _ l => if_pos l,rfl,rfl⟩
  intro i lo hi
  have q := ((Choral.base (g x)) (i+8970).toNat (by omega)).trans
    ((Choral.base (g y)) (i+8970).toNat (by omega)).symm
  rw [show (0:Int)-↑(8970:Nat)+↑(i+8970).toNat=i by omega] at q
  simpa only [u,if_pos hi] using q

theorem safe {i : Int} (x y : Row) (n : Nat) (lo : -1214≤i) (hi : i< -1182) :
    wire (-1182) (bank x) n i=wire (-1182) (bank y) n i := by
  apply wireSame _ (by omega)
  intro j a b
  apply putSame
  intro k u r
  apply putSame
  intro l p q
  exact known x y (1183+l) (by omega) (by omega)

theorem common (h : BaseAt x (-1182) (bank v) n) (g : BaseAt y (-1182) (bank w) n)
    (l : t<8*n+2) : run x t (-1206)=run y t (-1206) := by
  induction n generalizing x y t with
  | zero =>
    apply light_cone
    intro i a b
    rw [h i (by omega),g i (by omega)]
    exact safe _ _ _ (by omega) (by omega)
  | succ n ih =>
    by_cases u : t<8
    · apply light_cone
      intro i a b
      rw [h i (by omega),g i (by omega)]
      exact safe _ _ _ (by omega) (by omega)
    rw [show t=8+(t-8) by omega,run_add,run_add]
    exact ih h.next g.next (by omega)

theorem unchanged (h : t<8) (x : Row) (a e f : Bool) :
    exercise x a e f t (-1206)=run x t (-1206) := by
  have u : run (Carry.first x (-1182) e) t (-1206)=run x t (-1206) := by
    apply light_cone
    intro i _ l
    cases e
    · rfl
    rw [Carry.first,Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
      if_neg (by omega)]
  rw [←u,exercise]
  split
  · rfl
  rename_i v
  rw [show t=delay a+(t-delay a) by omega]
  rw [Nat.add_sub_cancel_left,run_add]
  apply light_cone
  intro i _ l
  cases f
  · rfl
  rw [Carry.next,Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
    if_neg (by omega)]

theorem exerciseAt (h : Stage x (-1182) (bank v) 71 (strip 9 a b))
    (g : BaseAt y (-1182) (bank w) 71) (l : t<570) (e f : Bool) :
    exercise x a e f t (-1206)=run y t (-1206) := by
  by_cases u : t<8
  · exact (unchanged u x a e f).trans (common h.1 g l)
  have d := Carry.date a
  rw [exercise,if_neg (by omega),show t-delay a=8-delay a+(t-8) by omega,run_add]
  have s := common (h.start e f).1 g.next (t:=t-8) (by omega)
  rwa [←run_add y,show 8+(t-8)=t by omega] at s

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
