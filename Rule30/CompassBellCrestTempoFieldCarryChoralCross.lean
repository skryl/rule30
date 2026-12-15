import Rule30.CompassBellCrestTempoFieldCarryChoralStock

/-! A stationary column 863 sites east of the returning marker.
Once the marker passes, the lower stock comparison applies.
Its earlier approach is covered by the long guaranteed strip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Two.Feedback.Five
open Rule30.HiddenTile
open Routing.Op (LeftEq)
open Fir (view)
open Ruler (frame)

def probe : Int := -7834
def target := Rearm.pin 1+863

variable {x y z : Row} {t : Nat} {a b c : Bool}

theorem passed (g : Rearm.Feed x 1) (s : x (Rearm.pin 1)=a)
    (l : 8920≤t) (h : 201≤target-↑t) : run x t target=stock (15+t) (target-↑t) := by
  let u := Rearm.elapsed a
  have e : u+(t-u)=t := by unfold u Rearm.elapsed;split <;> omega
  have f := Rearm.lane g s
  have v := Ash.corridor f (r:=t-u) (i:=target-↑t) (by
    unfold u target Rearm.pin
    cases a <;> simp only [Rearm.elapsed,Rearm.offset,if_false,if_true,
      Bool.false_eq_true] <;> omega)
  have eq (i : Int) (hi : i≥201) : Rearm.restore x u i=frame x u i := if_neg (by omega)
  rw [Ruler.same eq _ _ h,←Ruler.add,e,show 15+Rearm.elapsed a+(t-u)=15+t by
      unfold u at *;omega,frame,Int.sub_add_cancel] at v
  exact v

theorem late (a : Rearm.Armed x 1) (b : Rearm.Armed y 1)
    (e : ∀i<Rearm.pin 1,x i=y i) (l : 8920≤t) (h : t≤140037) :
    run x t target=run y t target := by
  by_cases u : 201≤target-↑t
  · rw [passed a.feed rfl l u,passed b.feed rfl l u]
  by_cases p : t<135233
  · have f := Ash.shield a b e (j:=target-↑t) (by omega) (t:=t) (by omega) p
    rwa [frame,frame,Int.sub_add_cancel] at f
  rw [show t=135232+(t-135232) by omega,run_add,run_add y]
  apply light_cone
  intro i _ hi
  have f := Ash.shield a b e (j:=i-135232) (t:=135232)
    (by unfold target Rearm.pin Rearm.stop at hi;omega) (by decide) (by decide)
  rwa [frame,frame,show i-135232+↑(135232:Nat)=i by omega] at f

theorem returned (g : Recur.Guard x (Oak.drive.make z) a)
    (h : Recur.Guard y (Oak.drive.make z) b) (l : 8920≤t) (q : t≤140037) :
    run x t 863=run y t 863 := by
  have p := late g.armed h.armed (fun i hi =>
    (g.1 (-Rearm.pin 1+i) (by omega)).trans (h.1 _ (by omega)).symm) l q
  rwa [Fir.view_run,Fir.view_run,view,view,
    show -Rearm.pin 1+target=863 by unfold target;omega] at p

theorem near (g : Has x (-8970) (prep a b)) (h : Has y (-8970) (prep a b))
    (l : t≤8920) : run x t 863=run y t 863 := by
  let i := 9833-t
  have r := spans a b t l
  have e : i<(sweep (prep a b) t).size := by unfold i;omega
  have u := ((stays g t l).1 i e).trans ((stays h t l).1 i e).symm
  rwa [show (-8970:Int)+↑t+↑i=863 by unfold i;omega] at u

theorem wave (g : LeftEq x (cover c (Oak.drive.make z)))
    (h : LeftEq y (cover c (Oak.drive.make z))) (p : x 0=y 0) (q : t≤140037) :
    run (Recur.out x) t 863=run (Recur.out y) t 863 := by
  by_cases l : 8920≤t
  · exact returned (emitted g) (emitted h) l q
  have f := ready g
  rw [p] at f
  exact near f (ready h) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
