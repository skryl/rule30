import Rule30.HiddenTileAshEntry
import Rule30.HiddenTileAshWave

/-! The westbound Queue job and the eastbound arithmetic return
have equal total duration and span. Every round begins at the
same physical site and ends back at that site. -/
namespace Rule30.HiddenTile.Ash
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Fir (view)

def command (hold : Bool) : Rearm.Command :=
  ⟨1,598,if hold then 0 else 1,by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<4)
      (show 1≤598+1 by decide))
    cases hold <;> decide⟩
def legs (hold : Bool) := (command hold).tile :: Guarded.delay 7
def circuit (hold : Bool) := Guarded.block wing (legs hold)
def period := 153004
def station : Int := -8713
def ground (hold : Bool) := Guarded.tape (fun _ => circuit hold) 0
def back (hold : Bool) := Guarded.compile (legs hold) (ground hold)
def start (hold s : Bool) := Guarded.constant (circuit hold) s

def Ready (p : Bool) (x : Row) := LeftEq x (ground p)
def East (p : Bool) (z : Row) := LeftEq z (back p) ∧ z 1=true

variable {x y : Row} {p s : Bool} {t : Nat}

theorem times (p : Bool) : Guarded.ticks (legs p)=140044 ∧ Guarded.cells (legs p)=131354 := by
  rw [legs,Guarded.ticks,Guarded.cells,Guarded.delay.ticks,Guarded.delay.cells]
  change Rearm.duration 1 598+7=140044 ∧ 5420+116352*1+16*598+2*7=131354
  unfold Rearm.duration Rearm.opening
  omega

theorem size (p : Bool) : (circuit p).ticks=period ∧ (circuit p).cells=period := by
  change wing.ticks+Guarded.ticks (legs p)=period ∧ wing.cells+Guarded.cells (legs p)=period
  rw [(times p).1,(times p).2]
  exact ⟨rfl,rfl⟩

theorem initialized (p s : Bool) : Ready p (start p s) ∧ start p s 0=s :=
  ⟨fun _ h => if_pos h,by simp [start,Guarded.constant,Guarded.seed]⟩

theorem Ready.loaded (g : Ready p x) : LeftEq x (prepare (back p)) := by
  let r : Guarded.Stream := fun _ => circuit p
  have h := Guarded.supply r 0
  rw [Guarded.repeated (p:=r) (i:=0) (k:=1) (fun _ _ => rfl)] at h
  exact LeftEq.trans g h

theorem Ready.window (g : Ready p x) : Spruce.Window (tape x) (x 0) :=
  (ready g.loaded).window

theorem Ready.east (g : Ready p x) : East p (Ash.east x) ∧ Ash.east x 0=(!x 0) := by
  obtain ⟨a,b,c⟩ := output g.loaded
  exact ⟨⟨a,c⟩,b⟩

theorem East.leg (h : East p x) :
    LeftEq x (Rearm.tile (command p) (Guarded.compile (Guarded.delay 7) (ground p))) := h.1

theorem East.sample (a : East p x) (b : East p y) (h : t≤140044) :
    run x t (-23)=(if pulse t then x 0 else run y t (-23)) := by
  have u : Rearm.Armed (view x (-Rearm.pin 1)) 1 := by
    have q := (Rearm.tile.load a.leg a.2).1
    have f : Rearm.align x (command p)=view x (-Rearm.pin 1) := by
      funext i
      exact congrArg x (Int.add_comm i _)
    rw [f] at q
    exact q
  have v : Rearm.Armed (view y (-Rearm.pin 1)) 1 := by
    have q := (Rearm.tile.load b.leg b.2).1
    have f : Rearm.align y (command p)=view y (-Rearm.pin 1) := by
      funext i
      exact congrArg y (Int.add_comm i _)
    rw [f] at q
    exact q
  have z := synchronized u v (fun i hi =>
    (a.1 (-Rearm.pin 1+i) (by omega)).trans (b.1 _ (by omega)).symm) h
  rwa [Fir.view_run,Fir.view_run,view,view,view,
    show -Rearm.pin 1+probe 1= -23 by unfold probe;omega,show -Rearm.pin 1+Rearm.pin 1=0 by omega] at z

theorem East.action (a : East p x) :
    let z := view (run x 140044) 8690
    Ready p z ∧ z 0=(p && !x 0) := by
  have g := Guarded.go (legs p) (y:=ground p) a.1 a.2
  have e : Guarded.after x (Guarded.ticks (legs p)) (Guarded.cells (legs p))=
      view (run x 140044) 8690 := by
    funext i
    rw [Guarded.after,Rotor.Front.shift,Ruler.frame,(times p).1,(times p).2,view]
    congr 1;omega
  dsimp only at g
  rw [e] at g
  refine ⟨g.2.1,g.2.2.1.trans ?_⟩
  rw [legs,Guarded.compute,Guarded.delay.compute]
  change (command p).apply (x 0)=(p && !x 0)
  rw [Rearm.Command.apply]
  cases p <;> cases x 0 <;> rfl

theorem shift (x : Row) (u : Nat) :
    view (run (east x) u) 8690=run x (12960+u) := by
  funext i
  rw [east,Fir.view_run,←run_add,view,view,show (-8690:Int)+(8690+i)=i by omega]

theorem Ready.advance (g : Ready p x) :
    Ready p (run x period) ∧ run x period 0=(p && x 0) := by
  have q := g.east.1.action
  dsimp only at q
  rw [shift,g.east.2,Bool.not_not] at q
  exact q

theorem Ready.again (g : Ready p x) (k : Nat) : Ready p (run x (period*k)) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.advance.1

end Rule30.HiddenTile.Ash
