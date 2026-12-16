import Rule30.DoubleRelayReelStationWire

/-!
After the one-cell change, the part of the flight before the first
return still has exactly one candidate start. All later flights use
the original supply. Compare to an edit on B twelve ticks earlier.
-/
namespace Rule30.DoubleRelay.Reel.Station.Wire
open HiddenTile HiddenTile.Holly.Home
open Nand (touched)
open Feed (Stream Digit)
set_option Elab.async false

variable {x y : Row} {b c : Bool} {p : Nand.Pair} {f : Stream} {i t : Nat}

theorem flight (g : Live x f i (true,b) true) :
    Nine.Launched (Fir.view (run (touched x) 898) (-766)) 1027 (phase (pair b))
      (Holly.batch (Nine.landing false) (landing (f i) (tape f (i+1)))) := by
  have v : Nine.Flight false (CyclicScan.Twin.after (touched x) 11 (-12)) 1027
      (phase (pair b)) (landing (f i) (tape f (i+1))) := ⟨by decide,launch g.ready⟩
  have z := v.launching
  rw [Nine.start,CyclicScan.Twin.after,show ForwardLoom.Braid.view=Fir.view by rfl,
    Fir.view_run,← run_add] at z
  have e : Fir.view (Fir.view (run (touched x) 898) (-12)) (-754)=
      Fir.view (run (touched x) 898) (-766) := by
    funext j
    rw [Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  rw [show 11+887=898 by rfl,e] at z
  exact z

theorem hears (g : Live x f i (true,b) true) (u : Nat) (l : u≤9752) :
    run (touched x) (898+u) sensor=Nine.beat (phase (pair b)) u := by
  have z := (flight g).free.hears (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [Fir.view_run,← run_add,Fir.view] at z
  simpa only [Nine.beat,true_and] using z

theorem emits (g : Live x f i (true,false) true) : lamp.fires (run (touched x) 898) := by
  have a := flight g
  rw [show phase (pair false)=0 by decide] at a
  rw [lamp.atView,Nine.fires]
  intro j l u
  rw [Fir.view,show (18:Int)+(-784+j)= -766+j by omega]
  change Fir.view (run (touched x) 898) (-766) j=Nine.signal j
  rw [Nine.signal]
  split
  · rename_i z
    rw [a.2.1 _ z,Nine.arm,if_neg (by unfold Nine.rail;omega)]
  have r := a.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

theorem blank (g : Live x f i (true,b) true) (u : Fin 10) :
    run (touched x) (646+u.val) sensor=false := by
  have e : ∀j,j<0 → touched x j=run x 12 j := fun j l => if_neg (by omega)
  rw [linked e _ (by omega),show 12+(646+u.val)=658+u.val by omega]
  exact g.ready.blank u

theorem beforeReturn (g : Live x f i (true,b) true) (lt : t<12216) :
    watch (touched x) t ↔ t=898 ∧ b=false := by
  constructor
  · intro w
    have a : 898≤t+486 := by
      apply Decidable.byContradiction
      intro z
      let v := 646-t
      obtain ⟨u,h⟩ := Nine.high v
      rw [← w _ (by unfold v;omega),show t+(v+u.val)=646+u.val by unfold v;omega,
        blank g] at h
      contradiction
    have l : t+587≤898+9752 := by
      apply Decidable.byContradiction
      intro z
      let v := 12216+658-t
      obtain ⟨u,h⟩ := Nine.high v
      rw [← w _ (by unfold v;omega),show t+(v+u.val)=12216+(658+u.val) by unfold v;omega,
        run_add,←returned,(written g).ready.blank] at h
      contradiction
    let u := t+486-898
    have r := w 486 (by decide)
    have q := w 587 (by decide)
    rw [show Nine.beat 0 486=false by decide,show t+486=898+u by unfold u;omega,
      hears g _ (by unfold u;omega)] at r
    rw [show Nine.beat 0 587=true by decide,show t+587=898+(u+101) by unfold u;omega,
      hears g _ (by unfold u;omega)] at q
    obtain ⟨d,e⟩ := MovingReel.watch.drop r q
    have s : phase (pair b)=0 ↔ b=false := by cases b <;> decide
    exact ⟨by unfold u at e;omega,s.mp d⟩
  rintro ⟨rfl,rfl⟩
  exact lamp.confirmed (emits g)

theorem resume (x : Row) (u t : Nat) : watch x (u+t) ↔ watch (run x u) t := by
  simp only [watch,Nat.add_assoc,run_add]

theorem equivalent (g : Live x f i (true,b) true) (t : Nat) :
    lamp.fires (run (touched x) t) ↔ watch (touched x) t := by
  by_cases l : t<12216
  · refine ⟨lamp.confirmed,fun w => ?_⟩
    obtain ⟨rfl,rfl⟩ := (beforeReturn g l).mp w
    exact emits g
  rw [show t=12216+(t-12216) by omega,run_add,resume]
  exact (written g).equivalent _

theorem common (g : Live x f i p c) (d : Live y f i p c) (t : Nat) :
    watch x t ↔ watch y t := by
  rw [g.heard,d.heard]
  apply exists_congr
  intro k
  rw [←g.active k,←d.active k]

theorem heard (g : Live x f i (true,b) true) (t : Nat) :
    watch (touched x) t ↔ watch (Digit.b.edit x) (12+t) := by
  have q := g.edit .b
  by_cases l : t<12216
  · rw [beforeReturn g l,q.heard]
    have e : marked (Digit.b.edit x) 0 ↔ b=false :=
      (markedAt q).trans (by cases b <;> decide)
    constructor
    · rintro ⟨rfl,z⟩
      exact ⟨0,rfl,e.mpr z⟩
    rintro ⟨k,z,h⟩
    unfold moment period at z
    have a : k=0 := by omega
    subst k
    exact ⟨by omega,e.mp h⟩
  · rw [show t=12216+(t-12216) by omega,
      show 12+(12216+(t-12216))=period+(t-12216) by unfold period;omega,resume,resume]
    have a := q.next
    have e : Feed.update (Digit.b.changed (true,b) true).1
        (Digit.b.changed (true,b) true).2=(b,true) := by cases b <;> rfl
    rw [e] at a
    exact common (written g) a _

theorem detect (g : Live x f i (true,b) true) (t : Nat) :
    lamp.fires (run (touched x) t) ↔ lamp.fires (run (Digit.b.edit x) (12+t)) :=
  (equivalent g _).trans ((heard g _).trans ((g.edit .b).equivalent _).symm)

end Rule30.DoubleRelay.Reel.Station.Wire
