import Rule30.CompassBellApertureSevenSoundPortClashJoin

/-! The eleven-tick western approach and the 1001 pulse clock.
The two changed sites at the meeting time are checked together. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Meet (Regular plain ok)

private theorem applyMask (x : Row) (i : Int) :
    mask x i=if i=6 ∨ i=7 then !x i else x i := by
  by_cases a : i=6
  · subst i; rw [six,if_pos (by omega)]
  by_cases b : i=7
  · subst i; rw [seven,if_pos (by omega)]
  rw [outside a b,if_neg (by omega)]

def prism : Nat := 0x1329c71ca

private def exampleRow : Row :=
  fun i => if i≤ -4 then prism.testBit (i+15).toNat else Compare.base i

private theorem slice : Has exampleRow (-15) 34 prism := by
  have q : ∀i : Fin 34,prism.testBit i.val=exampleRow (-15+↑i.val) := by decide +kernel
  exact fun _ h => q ⟨_,h⟩

private theorem coincide (m : Nat) (i : Int) (g : -4≤i) (h : i≤7) :
    run exampleRow 11 i=run (west m) (date m) i := by
  have q : ∀u : Fin 12,(evolve prism 11).testBit u.val =
      if (-4:Int)+↑u.val=6 ∨ (-4:Int)+↑u.val=7 then !(Compare.base (-4+↑u.val-41*11))
      else Compare.base (-4+↑u.val-41*11) := by decide +kernel
  have e := slice.after (m:=12) 11 (by decide)
  obtain ⟨u,rfl⟩ : ∃u : Nat,i= -4+↑u := ⟨(i+4).toNat,by omega⟩
  rw [show (-15:Int)+↑(11:Nat)= -4 by decide] at e
  rw [←e _ (by omega),target,applyMask,Meet.aligned,
    show date m%13=11 by unfold date;omega]
  exact q ⟨u,by omega⟩

theorem window (m : Nat) : Has (run (west m) (date m-11)) (-15) 34 prism := by
  let y := run (west m) (date m-11)
  have v (i : Int) (h : i> -4) : exampleRow i=y i := by
    rw [exampleRow,if_neg (by omega)]
    unfold y
    rw [(westFlight m _).2 _ (by unfold pin date;omega),Meet.aligned,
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

variable {m n t : Nat}

private def verify (u : Nat) :=
  let z := evolve prism u
  let read := fun i => z.testBit (11-u+i)
  ok u (read 0) (read 1) (read 2) (read 3) (read 4)

private instance checkable (u : Nat) : Decidable (verify u) := by
  unfold verify
  infer_instance

theorem passing (h : date m-11≤t) (l : t≤date m) : Regular (run (west m) t) t := by
  let u := t-(date m-11)
  have e : u≤11 := by unfold u;omega
  have a : ∀k : Fin 12,verify k.val := by decide +kernel
  have g := a ⟨u,by omega⟩
  have b := (window m).after (m:=16-u) u (by omega)
  rw [←run_add,show date m-11+u=t by unfold u;omega] at b
  dsimp only [verify] at g
  rw [b _ (by omega),b _ (by omega),b _ (by omega),b _ (by omega),b _ (by omega),
    show (-15:Int)+↑u+↑(11-u+0:Nat)= -4 by omega,
    show (-15:Int)+↑u+↑(11-u+1:Nat)= -3 by omega,
    show (-15:Int)+↑u+↑(11-u+2:Nat)= -2 by omega,
    show (-15:Int)+↑u+↑(11-u+3:Nat)= -1 by omega,
    show (-15:Int)+↑u+↑(11-u+4:Nat)=0 by omega] at g
  rw [Regular,show t%13=u by unfold u date;unfold date at h l;omega]
  exact g

theorem regularWest (l : t≤date m) : Regular (run (west m) t) t := by
  by_cases a : date m-11≤t
  · exact passing a l
  exact (plain (Sound.Port.wall t)).copy fun i hi _ =>
    ((westFlight m t).2 i (by unfold pin;omega)).symm

theorem before (l : m≤n) (h : t≤date m) : Regular (run (row m n) t) t :=
  (regularWest h).copy fun i _ hi => (joined l h i hi).symm


end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
