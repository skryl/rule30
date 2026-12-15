import Rule30.CompassBellCrestTempoFieldCarryArcoWrite

/-! Either single write enters the other permanent phase after ten ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


def after (x : Row) (e f : Bool) := view (run (post x e f) 9) 1

variable {x : Row} {s e f : Bool} {i : Int} {t : Nat}

theorem safe (x : Row) (e : Bool) (l : i<0) : Duo.mark x 0 e i=x i := by
  cases e <;> simp [Duo.mark,Difference.Pivot.Five.Stock.flip,show i≠0 by omega]

theorem behind (x : Row) (e f : Bool) (l : i< -11) : after x e f i=face x 1 i := by
  rw [after,view,face,view,show 10*1=1+9 by decide,run_add]
  apply light_cone
  intro j a b
  rw [post,safe _ _ (by omega),mid]
  apply light_cone
  intro z l u
  exact safe _ _ (by omega)

set_option maxHeartbeats 1000000 in
theorem aligned (g : e≠f) : ∀j : Fin 57,
    (sweep (line e f) 9).bits.testBit j.val=Trill.head true (↑j.val-55) := by
  cases e <;> cases f <;> first | contradiction | decide +kernel

theorem other (h : Stable x false) (g : e≠f) : Stable (after x e f) true := by
  apply persistent
  intro i l
  change i≤1 at l
  by_cases p : i< -55
  · rw [behind _ _ _ (by omega),h _ _ (by change i≤8;omega),
      Trill.head,Trill.head,if_neg (by omega),if_neg (by omega)]
  have a : Shape x false := by simpa [Trill.Shape,face,view,run] using h 0
  have u : 65-9<(sweep (line e f) 9).size := width e f ⟨9,by decide⟩
  have v := (steps a e f (t:=9) (by decide)).1 (i+55).toNat (by omega)
  have b := aligned g ⟨(i+55).toNat,by omega⟩
  dsimp only at b
  rw [b,show (↑(i+55).toNat:Int)-55=i by omega,
    show (-63:Int)+↑(9:Nat)+↑(i+55).toNat=1+i by omega] at v
  exact v

theorem onward (x : Row) (e f : Bool) (t : Nat) :
    view (trace x e f (10+t)) 1=run (after x e f) t := by
  rw [show 10+t=8+t+2 by omega,trace,after,Fir.view_run,←run_add,
    show 8+t+1=9+t by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
