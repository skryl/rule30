import Rule30.FlareBeamDock

/-! Calendar phase 124 makes the ordinary exterior fit all the way back to tick zero. The receiver never reads the appointment date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

def Fits (t : Nat) (a : Int) := 32*↑t+13≤a ∧ (38+a+39*↑t)%143=124

theorem Fits.position (f : Fits t a) : pos ((a-8)/13).toNat=a := by
  unfold pos site Fits at *
  omega

theorem Fits.exterior (f : Fits t a) (w : Cover x t a) (v : u≤t) :
    Base (run x u) 13 (51+39*↑u) := by
  have k : Base (run (run x u) (t-u)) a 124 := by
    rw [←run_add,Nat.add_sub_of_le v]
    exact w
  have g := Back.past k
  intro i l
  rw [g i (by unfold Fits at f;omega)]
  exact same (by unfold Fits at f;omega)

theorem Fits.ready (f : Fits t a) (w : Cover x t a) : Armed x (site 0) := by
  have z : Base x 13 51 := f.exterior w (Nat.zero_le t)
  rw [show site 0=9 by decide]
  refine ⟨fun i l => ?_,?_⟩
  · rw [z i (by omega),show 47+(i-9)=51+(i-13) by omega]
  rw [wrd,wrd,wrd,wrd,wrd,z _ (by decide),z _ (by decide),z _ (by decide),z _ (by decide)]
  decide

theorem Fits.waiting (f : Fits t a) (w : Cover x t a) : waiting x t :=
  fun _ v => (f.exterior w (Nat.le_of_lt v)).quiet (by decide) (by omega)

theorem alarm (f : Fits t a) (h : Quiet.Beam x t a b r) (z : 5≤r) :
    Column.detects (install x t a) ↔ b=true := by
  have w := holds x t a
  have g := beam h
  have p := f.position
  exact detects (n:=((a-8)/13).toNat) (by rw [p];exact g) z (by rw [p];exact w)
    (f.ready w) (f.waiting w)

theorem sent (f : Fits t a) (h : Quiet.Beam x t a true r) (z : 2≤r) :
    Column.initialPair (install x t a) (t+2*a.toNat-2) ∧
    Column.Heartbeat.breaks (install x t a) (t+2*a.toNat-1) := by
  have w := holds x t a
  have p := f.position
  have s := signal (n:=((a-8)/13).toNat)
    (by rw [p];exact beam h) z (by rw [p];exact w) (f.ready w) (f.waiting w)
  unfold pos site at p
  rwa [show t+2*a.toNat-2=t+14+26*((a-8)/13).toNat by omega,
       show t+2*a.toNat-1=t+15+26*((a-8)/13).toNat by omega]

theorem closed (f : Fits t a) (h : Quiet.Beam x t a false r) (z : 5≤r) :
    Column.Heartbeat.intact (install x t a) := by
  have w := holds x t a
  have p := f.position
  exact intact (n:=((a-8)/13).toNat) (by rw [p];exact beam h) z (by rw [p];exact w)
    (f.ready w) (f.waiting w)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
