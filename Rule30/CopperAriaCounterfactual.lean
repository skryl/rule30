import Rule30.CopperAriaDelivery

/-! A true high flipped at contact disables all spatial reports. The whole receiving half-line keeps its period-thirteen rhythm, even for samples straddling the edit. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

/-- One diagnostic cell flip. No earlier row changes. -/
def change (z : Row) (T : Nat) (p : Int) (t : Nat) : Row :=
  if t<T then run z t else run (Copper.flip (run z T) p) (t-T)

variable (q : Socket) (u : Word)

def test := change (Chant.board q u) q.tick (Chant.port q)

theorem veto (a : run (Chant.board q u) q.tick (Chant.port q)=true) (t : Nat) :
    ¬Watched.alarm.fires (test q u t) := by
  rw [test,change]
  split
  · rename_i h
    exact (Chant.first q u a).2 t (by unfold Chant.due;omega)
  intro h
  have d := (Unison.receiver q u).mp ⟨t-q.tick,h⟩
  exact Bool.false_ne_true (d.symm.trans a)

theorem intact (a : run (Chant.board q u) q.tick (Chant.port q)=true) (t : Nat) :
    Lower (test q u t) 0 (4+(Chant.links q-(q.tick+1))+t) := by
  have l (s : Nat) (g : s≤q.tick) :=
    Coupler.rhythm (Bellows.initial q u) s fun i h p =>
      (Chant.first q u a).2 i (by unfold Chant.due;omega) ((atZero _).mpr p)
  rw [test,change]
  split
  · rename_i h
    exact l t (Nat.le_of_lt h)
  rename_i h
  have f : Lower (Unison.reset q u) 0 (4+(Chant.links q-(q.tick+1))+q.tick) := by
    intro i
    rw [Unison.reset,Copper.flip,if_neg (by unfold Chant.port;omega)]
    exact l _ (Nat.le_refl _) _
  have z (n : Nat) : ¬hit (run (Unison.reset q u) n) 0 := by
    intro g
    apply veto q u a (q.tick+n)
    rw [test,change,if_neg (by omega),Nat.add_sub_cancel_left,atZero]
    exact g
  have r := Coupler.rhythm f (t-q.tick) (fun i _ => z i)
  rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt h)] at r
  exact r

theorem unchanged (a : run (Chant.board q u) q.tick (Chant.port q)=true) (t : Nat) (i : Nat) :
    test q u (t+13) (0-↑i)=test q u t (0-↑i) := by
  rw [intact q u a (t+13) i,intact q u a t i,ground,ground,field,field,
    show (4+(Chant.links q-(q.tick+1))+(t+13))%13=
      (4+(Chant.links q-(q.tick+1))+t)%13 by omega]

end Rule30.Copper.Aria
