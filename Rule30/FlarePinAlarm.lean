import Rule30.FlarePinDock

/-! A stationary site sees a missing heartbeat exactly at the
predicted arrival, or continues oscillating forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a : Int} {b : Bool} {t u n m k : Nat}

open Beam (waiting)

def Fits (t : Nat) (a : Int) := 32*↑t+22≤a ∧ (38+a+39*↑t)%143=92

theorem Fits.position (f : Fits t a) : pos ((a-15)/13).toNat=a := by
  unfold pos site Fits at *
  omega

theorem Fits.exterior (f : Fits t a) (w : Port (run x t) a) (v : u≤t) :
    Base (run x u) 13 (51+39*↑u) := by
  have k : Base (run (run x u) (t-u)) (a-9) 83 := by
    rw [←run_add,Nat.add_sub_of_le v]
    exact w.1
  have g := Back.past k
  intro i l
  rw [g i (by unfold Fits at f;omega)]
  exact same (by unfold Fits at f;omega)

theorem Fits.ready (f : Fits t a) (w : Port (run x t) a) : Armed x (site 0) := by
  have z : Base x 13 51 := f.exterior w (Nat.zero_le t)
  rw [show site 0=9 by decide]
  refine ⟨fun i l => ?_,?_⟩
  · rw [z i (by omega),show 47+(i-9)=51+(i-13) by omega]
  rw [wrd,wrd,wrd,wrd,wrd,z _ (by decide),z _ (by decide),z _ (by decide),z _ (by decide)]
  decide

theorem Fits.waiting (f : Fits t a) (w : Port (run x t) a) : waiting x t :=
  fun _ v => (f.exterior w (Nat.le_of_lt v)).quiet (by decide) (by omega)


theorem trigger (f : Fits t a) (w : Port (run x t) a) (h : run x t a=true) :
    first x (t+2*a.toNat-2) := by
  have g := f.position
  let n := ((a-15)/13).toNat
  have d : pos n=a := g
  have e := (sent (n:=n) (x:=run x t) (by rwa [d]) (by rwa [d])).shift (f.waiting w)
  rw [show t+(28+26*n)=t+2*a.toNat-2 by unfold pos site at d;omega] at e
  exact e

theorem shut (f : Fits t a) (w : Port (run x t) a) (h : run x t a=false) :
    ¬rings x := by
  rintro ⟨u,e⟩
  by_cases l : u<t
  · exact f.waiting w _ l e
  have g := f.position
  apply quiet (n:=((a-15)/13).toNat) (x:=run x t) (by rwa [g]) (by rwa [g])
  exact ⟨u-t,by rw [←run_add,show t+(u-t)=u by omega];exact e⟩

theorem alarm (f : Fits t a) (w : Port (run x t) a) :
    Column.detects x ↔ run x t a=true := by
  rw [Column.equivalence (f.ready w)]
  cases h : run x t a
  · exact iff_of_false (shut f w h) (by decide)
  exact iff_of_true (trigger f w h).rings rfl

theorem clock (f : Fits t a) (w : Port (run x t) a) (h : run x t a=false) :
    Column.Heartbeat.intact x :=
  (Column.Heartbeat.exact_clock (f.ready w)).mpr (shut f w h)

theorem arrival (f : Fits t a) (w : Port (run x t) a) (h : run x t a=true) :
    Column.initialPair x (t+2*a.toNat-4) ∧ Column.Heartbeat.breaks x (t+2*a.toNat-3) := by
  have g := f.ready w
  have d := trigger f w h
  refine ⟨(Column.time g).mpr ?_,Column.Heartbeat.missing g ?_⟩
  · rwa [show t+2*a.toNat-4+2=t+2*a.toNat-2 by unfold Fits at f;omega]
  rwa [show t+2*a.toNat-3+1=t+2*a.toNat-2 by unfold Fits at f;omega]

theorem installed (f : Fits t a) (x : Row) : Column.detects (install x t a) ↔ run x t a=true := by
  rw [alarm f (holds x t a),rays _ _ _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
