import Rule30.PentaEqualTrio

/-! Any trial can also be realized by a single spatial intervention
at the third high. If only the third window survives, the whole ray
from that point eastward stays untouched. -/
namespace Rule30.Penta.Equal.Trio
open Rotor.Front.Pair.Compass
open Queue.Flare
open Watched.Control.Motion.Vault (Ray.walk)
open Retry (issue sourceSite)
open Tidepool (Edit)
open Pin.Passage (Verdict)
open TideKernel.Trio (short long)
open TideKernel.Cursor (skip)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
variable {x y f g b : Bool}

def arrival (x y : Bool) := issue x y+short+long
def site (x y : Bool) := Retry.whereAt x y+↑short+↑long

theorem spatial (x y f g b : Bool) :
    trial x y f g b=fun n =>
      if n<arrival x y then run (Retry.row x y) n 2
      else run (last x y f g b) (n-arrival x y) 2 := by
  have a := room x y
  have h : Edit.elapsed (program x y f g b)=arrival x y :=
    Match.Tide.elapsed _ _ _ _ _
  have q := Edit.through (Tidepool.stage (data x y) Retry.openAt)
    (program x y f g b) (Match.Tide.remote _ _ _ _ _ a.2) (by rw [h];unfold arrival;omega)
  have r : Edit.final (Pin.shift 165904 6) (program x y f g b) (Retry.row x y)=
      last x y f g b := by
    simp only [program,Match.Tide.trio,Edit.final,last,middle,first,Retry.whereAt,Int.natCast_add]
    rw [show (↑(sourceSite x y):Int)+↑short+Pin.shift 165904 6=
        ↑(sourceSite x y)+Pin.shift 165904 6+↑short by omega,
      show (↑(sourceSite x y):Int)+↑short+↑long+Pin.shift 165904 6=
        ↑(sourceSite x y)+Pin.shift 165904 6+↑short+↑long by omega]
  unfold Retry.row at r
  simp only [Nat.zero_add,Nat.not_lt_zero,if_false,Nat.sub_zero,h,r] at q
  exact q.symm

theorem west (x y f g b : Bool) (i : Int) (l : i<site x y) :
    last x y f g b i=
      run (Echo.cut (Retry.row x y) (issue x y) short (Retry.whereAt x y) f g) long i := by
  rw [last,Echo.switch_rest _ _ _ (by unfold site at *;omega),Echo.realize]
  rfl

theorem east (x y f g b : Bool) (i : Int) (l : site x y<i) :
    last x y f g b i=run (Retry.row x y) (arrival x y) i := by
  unfold site at l
  rw [last,Echo.switch_rest _ _ _ (by omega),middle,Echo.beyond _ _ _ _ (by omega),
    first,Echo.beyond _ _ _ _ (by omega),arrival,Nat.add_assoc]

theorem support (x y f g b : Bool) (i : Int)
    (l : i<Retry.whereAt x y-↑short-↑long ∨ site x y<i) :
    last x y f g b i=run (Retry.row x y) (arrival x y) i := by
  rcases l with p|p
  · rw [west _ _ _ _ _ _ (by unfold site;omega),arrival,run_add _ (issue x y+short) long]
    apply light_cone
    intro j u v
    exact Echo.farWest _ _ _ _ _ _ (by omega)
  exact east _ _ _ _ _ _ p

theorem collapsed (x y f b : Bool) :
    last x y f f b=Echo.cut (Retry.row x y) (issue x y) (short+long) (Retry.whereAt x y) f b := by
  rw [last,middle,show (f != f)=false by cases f <;> rfl,
    show ∀z i,Echo.switch z short i false=run z short from fun _ _ => rfl,
    Echo.realize,Int.natCast_add,Int.add_assoc]
  change Echo.switch (run (first x y f) short) long _ _=Echo.switch (first x y f) (short+long) _ _
  cases f != b
  · exact (run_add (first x y f) short long).symm
  funext j
  rw [Echo.switch,Echo.switch,if_pos rfl,if_pos rfl,DoubleRelay.Bobbin.Track.Quiet.Beam.veto,
    DoubleRelay.Bobbin.Track.Quiet.Beam.veto,←run_add]

theorem untouched (h : (x || y)=true) (f g : Bool) (i : Int) (l : site x y≤i) :
    last x y f g true i=run (Retry.row x y) (arrival x y) i := by
  by_cases e : site x y=i
  · rw [←e,site,(readings h f g true).2.2,arrival,(physical h).2.2]
  exact east _ _ _ _ _ _ (by omega)

theorem pivotal (h : (x || y)=true) :
    (∀i,i≠site x y → last x y false false true i=last x y false false false i) ∧
    last x y false false true (site x y)=true ∧
    last x y false false false (site x y)=false ∧
    ((∃n,Pin.Passage.pair (trial x y false false true) n) ↔
      ¬∃n,Pin.Passage.pair (trial x y false false false) n) := by
  refine ⟨fun i e => ?_,(readings h false false true).2.2,(readings h false false false).2.2,
    decisive h (by decide)⟩
  by_cases l : i<site x y
  · rw [west _ _ _ _ _ _ l,west _ _ _ _ _ _ l]
  rw [east _ _ _ _ _ _ (by omega),east _ _ _ _ _ _ (by omega)]

end Rule30.Penta.Equal.Trio
