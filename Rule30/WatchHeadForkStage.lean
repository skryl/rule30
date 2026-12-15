import Rule30.WatchHeadForkPreload

/-! A stage can include any odd positive number of Boolean
instructions. Its final balance must be nonnegative. A zero result
enters the next stage as a literal high control bit. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

open HeadGauge (balance ticksAt)
open Quad.Glider.Courier (paste)

structure Stage where
  radius : Nat
  jobs : Program
  size : jobs.length=2*radius+1

def Stage.time (a : Stage) := ticksAt a.radius
def Stage.start (a : Stage) (j : Int) := j-962*↑a.jobs.length
def Stage.exit (a : Stage) (j : Int) := a.start j-4
def Stage.phase (a : Stage) := 23-a.time%15
def Stage.value (a : Stage) (q : Bool) := balance 1 q a.jobs
def Stage.valid (a : Stage) (q : Bool) := 0≤a.value q
def Stage.due (a : Stage) (q : Bool) := (a.value q/2).toNat
def Stage.result (a : Stage) (q : Bool) := decide (a.value q=0)

def Stage.layout (a : Stage) (j : Int) : Row := fun k =>
  read (load a.jobs blank) 8 (j-1-k).toNat

def Stage.place (a : Stage) (j : Int) (y : Row) :=
  paste (a.layout j) (preload (a.start j) a.phase y a.time) (a.start j)

def Entry (x : Row) (j : Int) (q : Bool) (y : Row) := unit q x j ∧ Below x y j

variable {x y : Row} {j : Int} {q : Bool} {a : Stage}

theorem Stage.proper (a : Stage) (j : Int) : a.start j+962≤j := by
  have e := a.size
  unfold start
  omega

theorem Stage.arithmetic (g : a.valid q) :
    elapsed q a.jobs=a.time+15*a.due q ∧
    decide (a.due q=0)=a.result q := by
  have r := a.size
  have c := (count q a.jobs).1
  unfold Stage.time ticksAt Stage.due Stage.result Stage.valid Stage.value balance at *
  exact ⟨by omega,decide_eq_decide.mpr (by omega)⟩

theorem Stage.layout_deck (a : Stage) (j : Int) (x : Row) :
    Deck (paste x (a.layout j) j) j 8 (load a.jobs blank) := by
  apply read_deck
  intro i
  rw [paste,if_pos (by omega),layout,show (j-1-(j-1-↑i)).toNat=i by omega]

theorem Stage.socket (a : Stage) (j : Int) (y : Row) : Socket (a.place j y) j := by
  have w := HeadGauge.trim (a.layout_deck j y)
  have u : Has (paste y (a.layout j) j) (j-6) 6 (HeadGauge.front 8 >>> 2) := by
    intro i l
    rw [Nat.testBit_shiftRight,w _ (by omega)]
    congr 1
    omega
  have r : Socket (paste y (a.layout j) j) j := u.replace (Nat.le_refl _) (by decide +kernel)
  have e := a.proper j
  intro i l
  rw [r _ l,place,paste,if_pos (by omega),paste,if_neg (by omega)]

theorem model (h : Entry x j q (a.place j y)) :
    Live (paste x (a.layout j) j) j q (load a.jobs blank) ∧
    ∀ k≥a.start j,x k=paste x (a.layout j) j k := by
  refine ⟨⟨?_,a.layout_deck j x⟩,?_⟩
  · intro i l
    rw [paste,if_neg (by omega)]
    exact h.1 i l
  intro k l
  rw [paste]
  split
  · rename_i b
    rw [h.2 k b,Stage.place,paste,if_neg (by omega)]
  rfl

theorem boundary (h : Entry x j q (a.place j y)) (g : a.valid q) :
    Quiet x (a.start j) a.phase a.time ∧
    Countdown (frame x a.time) (a.start j) (a.due q) (answer q a.jobs) := by
  obtain ⟨f,e⟩ := model h
  have d := HeadGauge.due a.jobs f
  have r := a.arithmetic g
  rw [r.1] at d
  have watch : Quiet x (a.start j) a.phase (a.time+15*a.due q) := by
    intro u l
    obtain ⟨p,v,b,_⟩ := d.earlier u l
    change Rail _ (a.start j) p at b
    have w : p%15=(a.phase+u)%15 := by unfold Stage.phase;omega
    unfold Rail beat drive at b ⊢
    rw [same e u _ (Int.le_refl _),same e u _ (by omega),←w]
    exact b
  refine ⟨fun u l => watch _ (by omega),?_,?_⟩
  · intro k l
    have w := watch (a.time+k) (by omega)
    rw [←add]
    simpa only [Rail,beat,drive,show (a.phase+(a.time+k))%15=(8+k)%15 by
      unfold Stage.phase;omega] using w
  intro i l
  rw [←add,same e _ _ (by omega)]
  exact d.ready.1 i l

end Rule30.HeadFork
