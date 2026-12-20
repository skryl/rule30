import Rule30.GridRevisitQuartRaw

/-!
A recurrent register with two independently writable cells on each
visit. The extra 131 units of eastward travel compensate for decoding
and encoding. Changing one of the two cells changes no other site.
-/
namespace Rule30.Grid.Revisit.Quart.Raw
open HiddenTile
open Fir (view)
open Routing.Op (LeftEq)
open Holly.Home (issue Flight)

def write (a : Job) : Holly.Map := fun i => source (a.table (Job.decode i))
def trip (a : Job) (y : Row) :=
  send (beam a.data a.floor (receive (issue (a.travel+131) (write a) (pack y))))
def load (a : Job) (y : Row) := unpack (trip a y)
def duration (a : Job) := a.duration+1587

theorem restored (a : Job) (i : Face.Index) : write a (Face.code i)=source (a.table i) := by
  rw [write,(by decide : ∀i : Face.Index,Job.decode (Face.code i)=i) i]

variable {x y : Row} {a : Job} {s : State} {i : Int}

theorem landed (h : Quart.At x s (trip a y)) (g : a.legal s) :
    Holly.Packet (view (run x a.landing) a.point) (issue (a.travel+131) (write a) (pack y))
      (Face.code (a.bucket s)) := by
  unfold trip at h
  have p := started h
  have q := measured p.1 p.2 g
  have b := received q.1 q.2
  rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,view_add,view_add,
    show (-844:Int)+(port a.data a.floor+ -61)=a.point by unfold Job.point;omega,
    show 1152+(cut a.data a.floor+217)=a.landing by unfold Job.landing;omega] at b
  exact b

theorem returned (h : Quart.At x s (trip a y)) (g : a.legal s) :
    At (view (run x (a.duration+1314)) 126) (a.step s) y := by
  have p := Job.geometry g
  have f : Flight (view (run x a.landing) a.point) (a.travel+131) (Face.code (a.bucket s))
      (write a) (pack y) := ⟨by omega,landed h g⟩
  have q := f.output
  rw [Fir.view_run,←run_add,view_add,restored] at q
  have u := closed q
  rw [Fir.view_run,←run_add,view_add,
    show a.point+(↑(a.travel+131:Nat)-5752)+ -5=126 by omega,
    show a.landing+(12017+10*(a.travel+131))+4=a.duration+1314 by unfold Job.duration;omega] at u
  exact u

theorem At.advance (h : At x s (load a y)) (g : a.legal s) :
    At (run x (duration a)) (a.step s) y := by
  unfold load at h
  have u := returned h.opened g
  rw [Fir.view_run,←run_add,view_add,show (-126:Int)+126=0 by omega,
    show 273+(a.duration+1314)=duration a by unfold duration;omega] at u
  have zero (x : Row) : view x 0=x := by funext i;rw [view,Int.zero_add]
  rwa [zero] at u

theorem At.trial (h : At x s (load a y)) (r : State) (g : a.legal r) :
    At (run (edit x r) (duration a)) (a.step r) y :=
  (h.editable r).advance g

def seed (y : Row) (s : State) : Row := fun i =>
  if i<0 then y i else if i<9 then (bits s).testBit i.toNat else false

theorem initial (y : Row) (s : State) : At (seed y s) s y := by
  constructor
  · intro i hi
    rw [seed,if_pos hi]
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),show (0+↑i:Int).toNat=i by omega]

theorem same (z : a.legal s) (l : i<0)
    (h : ∀k, i+↑(duration a)≤k → k<0 → x k=y k) :
    load a x i=load a y i := by
  rw [load,load,unpack,unpack]
  apply Holly.Home.batchSame spins safe l
  intro v j b
  change i+19*↑(3:Nat)≤v at j
  apply Holly.Home.loadSame next b
  intro w c d
  rw [show Holly.cost next=18 by decide] at c
  rw [trip,trip,send,send,Holly.Home.Launch,Holly.Home.Launch]
  apply Holly.Home.batchSame Holly.Home.send Holly.Home.outgoing d
  intro t p _
  change w+19*↑(25:Nat)≤t at p
  rw [Holly.Home.cold,Holly.Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro m q _
    rw [view,view,lower,lower]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro u e _
      rw [view,view,beam,beam]
      split
      · apply Birch.sameUnder _ _ _ _ (by unfold port;omega)
        intro r a₁ _
        rw [view,view,receive,receive]
        split
        · apply Birch.sameUnder _ _ _ _ (by omega)
          intro o a₂ a₃
          rw [view,view]
          apply Threshold.flightSame _ _ (by omega)
          intro k a₄ a₅
          rw [pack,pack]
          split
          · apply Birch.sameUnder _ _ _ _ (by omega)
            intro j a₆ a₇
            rw [view,view]
            have := (Job.geometry z).2.1
            unfold Job.point at this
            unfold duration Job.duration Job.landing at h
            exact h _ (by omega) (by omega)
          rfl
        rfl
      rfl
    rfl
  rfl

end Rule30.Grid.Revisit.Quart.Raw
