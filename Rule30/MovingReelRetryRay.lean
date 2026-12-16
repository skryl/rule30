import Rule30.MovingReelRetryDock

/-! The prepared pin is on a genuine moving rank, certified by the
rightmost difference on the ordinary evolving row. -/
namespace Rule30.MovingReel
namespace Retry
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)

namespace Dock
variable (d : Dock) (v : Bool)

theorem finite : Edge.Finite (d.initialRow v) := ⟨_,d.support v⟩

theorem flipBoard :
    Rightmost (frame (d.board v) d.r.period) (d.board v) d.pin := by
  have h : Rightmost (frame (Copper.place d.r.x (-d.pin)) d.r.period)
      (Copper.place d.r.x (-d.pin)) d.pin := by
    constructor
    · rw [frame,Copper.translate,Copper.place,←Int.add_assoc,show -d.pin+d.pin=0 by omega]
      exact d.r.flip.1
    intro i l
    rw [frame,Copper.translate,Copper.place,←Int.add_assoc]
    exact d.r.flip.2 _ (by omega)
  apply Copper.GuardMeet.transfer h
  intro i l
  rw [d.east _ _ l,Copper.place,show -d.pin+i=i-d.pin by omega]

theorem flip : Rightmost (frame (d.initialRow v) d.r.period) (d.initialRow v) d.head := by
  let x := d.initialRow v
  let p := d.r.period
  have h : Rightmost (frame (frame x p) d.time) (frame x d.time) d.head := by
    rw [←Ruler.add,Nat.add_comm,Ruler.add]
    have a (i : Int) : frame x d.time i=d.board v (i+↑d.time) := by
      rw [frame];exact congrFun (d.mounted v) _
    have k (i : Int) : frame (frame x d.time) p i=frame (d.board v) p (i+↑d.time) := by
      rw [←Ruler.add,frame,frame,Int.natCast_add,run_add,show run x d.time=d.board v from d.mounted v,
        Int.add_assoc]
    constructor
    · rw [k,a,head,Int.sub_add_cancel];exact (d.flipBoard v).1
    intro i l
    rw [k,a]
    exact (d.flipBoard v).2 _ (by unfold head at l;omega)
  have z := Edge.previous ((d.finite v).frame p) (d.finite v) (a:=d.head+1)
    (t:=d.time) (fun i l => h.2 i (by omega))
  refine ⟨?_,fun i l => z _ (by omega)⟩
  intro e
  apply h.1
  apply Ruler.same (a:=d.head) _ _ _ (Int.le_refl _)
  intro i l
  by_cases w : i=d.head
  · subst i;exact e
  exact z _ (by omega)

theorem repeating :
    ∃u q : Nat,0<q ∧ ∀i≤(-1:Int)-u,d.initialRow v (i-q)=d.initialRow v i := by
  let t := lead (d.time+24) d.m+17
  have g : Receiving (run (d.initialRow v) t) (initial v) := (d.passage v).operates d.even
  have h := Diagonal.Packets.Spatial.determines (r:=d.initialRow v)
    (a:=(-1:Int)-↑(t+speed:Nat)) (d:=speed) (by decide) (s:=t) (t:=t+speed)
    (by omega) (by
      intro i l
      rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,run_add,
        g.trip.returns.1 _ (by omega),g.1 _ (by omega)]
      congr 1;omega)
  obtain ⟨u,q,k,_,a⟩ := h.repeats
  exact ⟨t+speed+u,q,k,fun i l => a i (by omega)⟩

end Dock
end Retry
end Rule30.MovingReel
