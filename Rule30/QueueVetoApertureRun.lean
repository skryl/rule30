import Rule30.QueueVetoAperture

/-! Every real request of the stationary clock accepts this earlier
input. A one-cell intervention in the intermediate row, considered
separately from autonomous execution, reverses the returned label. -/
namespace Rule30.QueueVeto.Aperture
open TagRelay TagRelay.Apex
open TrackChime
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Fir (view)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Ruler (frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {x y : Row} {b : Bool} {m : Nat}

theorem localPort (s : Arrives x b) : Has (view x 276) 0 5 (Courier.word b) := by
  intro i h
  rw [view, Int.zero_add]
  exact s i h

theorem sample (h : Ready x (Octet.issue y) 5) (g : Input (run x 13722) b) :
    Octet.sample x=b :=
  (Sprint.read (localPort (courier h g))).2

theorem called (a : Octet.Armed x) (p : Octet.asked x m) :
    ∃ y,Ready (run x (1048576*m)) (Octet.issue y) 5 := by
  have z := Octet.loaded a m
  unfold Octet.tape Octet.slot at z
  have i := (Octet.enabled z).mp p
  rw [i] at z
  exact ⟨_,z⟩

theorem active (a : Octet.Armed x) (p : Octet.asked x m)
    (g : Input (run x (1048576*m+13722)) b) :
    Arrives (run x (1048576*m+13732)) b ∧ Octet.bit x m=b := by
  obtain ⟨_,z⟩ := called a p
  rw [run_add] at g
  rw [run_add]
  exact ⟨courier z g,sample z g⟩

def edit (x : Row) : Row := fun i => if i=284 then !x i else x i

theorem edited (s : Face x) (g : Input x b) : Face (edit x) ∧ Input (edit x) (!b) := by
  constructor
  · intro j a
    rw [edit,if_neg (by omega)]
    exact s _ a
  intro j a
  rw [edit,←g j a]
  have tab : ∀ u : Bool,∀ k : Fin 8,
      (guard (!u)).testBit k.val=(if 277+(k.val:Int)=284 then !(guard u).testBit k.val
      else (guard u).testBit k.val) := by decide +kernel
  exact tab b ⟨j,a⟩

theorem protectedWest (s : Face x) (g : Input x b) :
    Routing.Op.LeftEq (view (run (edit x) 10) 276) (view (run x 10) 276) := by
  intro j l
  rw [view,view]
  by_cases p : 276+j<274
  · apply light_cone
    intro i _ h
    rw [edit,if_neg (by omega)]
  let u := Center.Reverse.word x 264 2
  have h : Has x 264 2 u := fun _ l => Center.word_bit _ _ l
  have k : Has (edit x) 264 2 u := by
    intro i l
    rw [edit,if_neg (by omega)]
    exact h i l
  have z : Has x 266 19 (prefixBits b) := Has.append s g
  have v : Has (edit x) 266 19 (prefixBits (!b)) :=
    Has.append (edited s g).1 (edited s g).2
  let a := Center.Reverse.word x 285 1
  have r : Has x 285 1 a := fun _ l => Center.word_bit _ _ l
  have c : Has (edit x) 285 1 a := by
    intro i l
    rw [edit,if_neg (by omega)]
    exact r i l
  let out (u a : Nat) (b : Bool) :=
    evolve (join 1 2 u (join 1 19 (prefixBits b) a)) 10
  have aa : Has (run x 10) 274 2 (out u a b) :=
    (h.append (z.append r)).after 10 (by decide)
  have bb : Has (run (edit x) 10) 274 2 (out u a (!b)) :=
    (k.append (v.append c)).after 10 (by decide)
  have tab : ∀ w : Bool,∀ U : Fin 4,∀ A : Fin 2,
      agree 2 (out U.val A.val (!w)) (out U.val A.val w)=true := by decide +kernel
  have eq := bb.replace (Nat.le_refl _) (tab b
    ⟨u, Center.Reverse.short ..⟩ ⟨a, Center.Reverse.short ..⟩)
  let i := (j+2).toNat
  have il : i<2 := by unfold i;omega
  rw [show 276+j=274+(i:Int) by unfold i;omega,←aa i il,←eq i il]

theorem branch (h : Ready x (Octet.issue y) 5) (g : Input (run x 13722) b) :
    Ready (run x 14562) y (Octet.branch b) := by
  have z := Sprint.contact (x:=Octet.port x) (y:=y) (b:=b)
    ⟨Octet.arrival h,localPort (courier h g)⟩
  rw [Octet.port,Fir.view_run,←run_add] at z
  have flat (u : Row) : view (view u 276) (-276)=u := by
    funext i;rw [view,view];congr 1;omega
  rwa [flat] at z

theorem veto (h : Ready x (Octet.issue y) 5) (g : Input (run x 13722) b) :
    Ready (run (edit (run x 13722)) 840) y (Octet.branch (!b)) := by
  have f := lane h
  have k := protectedWest f g
  rw [←run_add] at k
  have z := Sprint.contact (x:=view (run (edit (run x 13722)) 10) 276) (y:=y) (b:=!b)
    ⟨k.trans (Octet.arrival h),localPort (land (edited f g).1 (edited f g).2)⟩
  rw [Fir.view_run,←run_add] at z
  have flat (u : Row) : view (view u 276) (-276)=u := by
    funext i;rw [view,view];congr 1;omega
  rwa [flat] at z

end Rule30.QueueVeto.Aperture
