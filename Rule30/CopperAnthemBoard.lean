import Rule30.CopperAnthemInputs

/-! The unedited moving simulation and the fixed two-site alarm on all four boards. The stationary verdict is exact for recurrence in this family. -/
namespace Rule30.Copper.Anthem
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
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

variable (h n : Nat)
def code := Chant.install (fun _ => rig h n) (adapter (rig h n) (rate h n))
def launch (x y : Bool) (j : Nat) := Quartet.time (rig h n) (rate h n) (tape h x y) j
def bit (x y : Bool) (j : Nat) := Quartet.raw (rig h n) (rate h n) (tape h x y) j

variable (x y : Bool)
theorem installed : (code h n).row (tape h x y)=row h n x y := by
  rw [code,Chant.unwrap];exact Chant.installed _ _

theorem ongoing (j : Nat) :
    let q := rig h n
    let u := tape h x y
    let c := Quartet.reader q (rate h n) u (odd h n)
    let a := Quartet.moving q (rate h n) u j
    (∀i w,parse c q.width a i w=true ↔ j=i ∧ w=(now h x y j).tape) ∧
      ∃t,0<t ∧ (∀v,Move c (shape p) a v ↔ v=t) ∧
        launch h n x y j+q.period*rate h n*t=launch h n x y (j+1) :=
  Quartet.simulation (rig h n) (rate h n) _ (odd h n) j (liveAll h x y _)

theorem rawHead {j : Nat} (l : j≤K h n) :
    (now h x y j).tape.head?=some (bit h n x y j) :=
  Quartet.literal (rig h n) _ _ (odd h n) l (liveAll h x y _)

theorem selectedHead : bit h n x y (K h n)=nand x y :=
  Option.some.inj ((rawHead h n x y (Nat.le_refl _)).symm.trans (signal h n x y))

theorem headSite :
    let q := rig h n
    let c := Quartet.reader q (rate h n) (tape h x y) (odd h n)
    let t := launch h n x y (K h n)
    run (row h n x y) t (c.tap (K h n+1)-Chant.base q+↑t)=nand x y ∧
      c.tap (K h n+1)-Chant.base q+↑q.tick=Chant.port q := by
  dsimp only
  rw [Quartet.reader,TrackSync.kept,Chant.tap _ _ (show K h n≤(rig h n).command from Nat.le_refl _)]
  exact ⟨selectedHead h n x y,Unison.atPort _⟩

theorem common (u v : Bool) {t : Nat} (e : t≤(rig h n).tick+1) {i : Int} (l : i≤41) :
    run (row h n x y) t i=run (row h n u v) t i :=
  Chant.prior (rig h n) _ _ e l

theorem first (e : nand x y=true) :
    Watched.Control.First (row h n x y) (Chant.due (rig h n)) :=
  Chant.first (rig h n) _ ((contact h n x y).trans e)

theorem never (e : nand x y=false) (t : Nat) :
    ¬Watched.alarm.fires (run (row h n x y) t) :=
  Chant.silent (rig h n) _ ((contact h n x y).trans e) t

theorem criterion : Watched.alarm.eventually (row h n x y) ↔ nand x y=true := by
  constructor
  · rintro ⟨t,w⟩
    by_cases g : nand x y=true
    · exact g
    exact False.elim (never h n x y (Bool.eq_false_iff.mpr g) t w)
  exact fun a => ⟨_,(first h n x y a).1⟩

theorem decision : Watched.alarm.eventually ((code h n).row (tape h x y)) ↔
    ∃i,Triple (root h x y) i := by
  rw [installed,criterion,outcome]

theorem repetition : Watched.alarm.eventually ((code h n).row (tape h x y)) ↔
    ∃j,∀i,Triple (root h x y) (j+i) ↔ i%40=0 := by
  rw [installed,criterion,recurring]

end Rule30.Copper.Anthem
