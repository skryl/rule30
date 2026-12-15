import Rule30.CompassBellApertureSevenSoundPortMeetJoin

/-! The last eleven approach ticks. Left permutivity in a finite
cone in its left strip allows a 34-bit prefix check, independently
of either counter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def prism : Nat := 0x1329c74f4

private def exampleRow : Row :=
  fun i => if i≤ -4 then prism.testBit (i+15).toNat else Compare.base i

theorem aligned (t : Nat) (i : Int) :
    run Compare.base t i=Compare.base (i-41*↑(t%13)) := by
  rw [Compare.drift,Compare.base,Compare.base,
    show (i-41*↑t-1)%533=(i-41*↑(t%13)-1)%533 by omega]

private theorem slice : Has exampleRow (-15) 34 prism := by
  have q : ∀i : Fin 34,prism.testBit i.val=exampleRow (-15+↑i.val) := by decide +kernel
  exact fun _ h => q ⟨_,h⟩

private theorem coincide (m : Nat) (i : Int) (g : -4≤i) (h : i≤7) :
    run exampleRow 11 i=run (west m) (date m) i := by
  have q : ∀u : Fin 12,(evolve prism 11).testBit u.val =
      if (-4:Int)+↑u.val=7 then !(Compare.base (7-41*11))
      else Compare.base (-4+↑u.val-41*11) := by decide +kernel
  have e := slice.after (m:=12) 11 (by decide)
  obtain ⟨u,rfl⟩ : ∃u : Nat,i= -4+↑u := ⟨(i+4).toNat,by omega⟩
  rw [show (-15:Int)+↑(11:Nat)= -4 by decide] at e
  rw [←e _ (by omega),target,Sentry.flip,Tower.trial,aligned,aligned,
    show date m%13=11 by unfold date;omega]
  exact q ⟨u,by omega⟩

theorem window (m : Nat) : Has (run (west m) (date m-11)) (-15) 34 prism := by
  let y := run (west m) (date m-11)
  have v (i : Int) (h : i> -4) : exampleRow i=y i := by
    rw [exampleRow,if_neg (by omega)]
    unfold y
    rw [(westFlight m _).2 _ (by unfold pin date;omega),aligned,
      show (date m-11)%13=0 by unfold date;omega]
    simp
  intro i hi
  rw [slice _ hi]
  change exampleRow _=y _
  apply Classical.byContradiction
  intro l
  obtain ⟨j,r⟩ := exists_rightmost (fun a=>l (congrFun a _)) v
  have a : j≤ -4 := by
    apply Int.le_of_not_gt
    intro e
    exact r.1 (v j e)
  have b : -15+↑i≤j := by
    apply Int.le_of_not_gt
    intro e
    exact l (r.2 _ e)
  have z := (r.after 11).1
  unfold y at z
  rw [←run_add,show date m-11+11=date m by unfold date;omega] at z
  exact z (coincide m _ (by omega) (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
