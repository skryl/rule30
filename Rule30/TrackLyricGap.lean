import Rule30.TrackLyricBurst

/-! A positive report on the unedited orbit. The pilot is always
present. Only the second slot samples the two incoming bits. A grant
starts a permanent train, otherwise the pilot remains isolated.
A listener needs only two matching pulses with the given gap. -/
namespace Rule30.TrackLyric.Gap
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East.StrikeGrid
open Two.Feedback.Five (Held)
open Memory (stored)
open Burst (trip stopped listen)
open Routing.Op (Pins)
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 1700

def loadSlot (n : Nat) (y : Row) :=
  if n=0 then Heartbeat.load false y else Paired.load (listen n) y

theorem carry (n : Nat) {x y : Row} {d : Nat} (h : Pins x d y) :
    Pins (loadSlot n x) (524288+d) (loadSlot n y) := by
  unfold loadSlot
  split
  · exact Heartbeat.loadPins false h
  exact Paired.loadPins _ h

def driver : Controller Nat := ⟨loadSlot,fun n {_ _ _} => carry n⟩
def stage (k : Nat) := min k 2
def stock := driver.supply stage
def install := driver.install stage 2 1 (stored false)

theorem repeats : Controller.Repeats stage 2 1 := by
  refine ⟨by decide,fun i h => ?_⟩
  unfold stage
  omega

theorem shape (k : Nat) (x : Row) :
    driver.load (stage k) x=if k=0 then Heartbeat.load false x else Paired.load (listen k) x := by
  change loadSlot (stage k) x=_
  rw [loadSlot,show listen (stage k)=listen k by
    unfold listen stage
    exact decide_eq_decide.mpr (by omega)]
  by_cases h : k=0
  · subst k
    rfl
  rw [if_neg (by unfold stage;omega),if_neg h]

def event (x : Row) (k : Nat) := if k=0 then !(stopped x (k+1)) else stopped x (k+1)

theorem phase {x y : Row} {q : Bool} (k : Nat)
    (h : Held x (driver.load (stage k) y) (stored q)) :
    let v := Paired.update (listen k) q (run x 69108 168) (run x 69116 165)
    Window (run x 69537) (if k=0 then !v else v) ∧
      Held (run x 524288) y (stored v) := by
  rw [shape] at h
  dsimp only
  by_cases e : k=0
  · rw [if_pos e] at h ⊢
    subst k
    have a := Heartbeat.cycle (q:=q) (a:=false) (y:=y) h
    exact ⟨a.2.1,a.2.2.2⟩
  rw [if_neg e] at h ⊢
  exact (Paired.cycle (a:=listen k) (q:=q) (y:=y) h).2

theorem round {x : Row} (k : Nat)
    (h : Held (run x (524288*k)) (stock k) (stored (stopped x k))) :
    Window (run x (524288*k+69537)) (event x k) ∧
      Held (run x (524288*(k+1))) (stock (k+1)) (stored (stopped x (k+1))) := by
  have a : Held (run x (524288*k)) (driver.load (stage k) (stock (k+1)))
      (stored (stopped x k)) := ⟨h.base.trans (driver.assembled stage k),h.data⟩
  rw [event,Burst.step,Nat.mul_succ,run_add,run_add,run_add,run_add]
  exact phase k a

theorem runs {x : Row} (h : Held x (stock 0) (stored false)) (k : Nat) :
    Held (run x (524288*k)) (stock k) (stored (stopped x k)) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (round k ih).2

theorem built (v : Word) : install.row v=driver.row stage (stored false) v :=
  driver.built repeats (fun k => (runs (driver.seed stage (stored false) []) k).base) v

theorem east (v : Word) (j : Int) (l : 8≤j) :
    install.row v j=v[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem output (v : Word) (t : Nat) :
    Penta.Toll.East.StrikeGrid.single (install.row v) t ↔
      ∃k,t=524288*k+70515 ∧ (k=0 ∨ trip (install.row v)=true) := by
  have h : Held (install.row v) (stock 0) (stored false) := by
    rw [built]
    exact driver.seed stage (stored false) v
  have g : Window.Tracks (install.row v) (event (install.row v)) :=
    fun k => (round k (runs h k)).1
  rw [Window.equivalent g,Window.allTicks g]
  apply exists_congr
  intro k
  by_cases e : k=0
  · simp [event,e,stopped]
  simp [event,e,stopped,show ¬k+1≤1 by omega]

def beat (x : Row) (t : Nat) := Penta.Toll.East.StrikeGrid.single x t
def report (x : Row) (t : Nat) := beat x t ∧ beat x (t+524288)

/-- Each detected pulse pair is consecutive. No synchronization or
initial silence test is part of the report. -/
theorem timing (v : Word) (t : Nat) :
    report (install.row v) t ↔ (∃k,t=524288*k+70515) ∧ trip (install.row v)=true := by
  rw [report,beat,beat,output,output]
  constructor
  · rintro ⟨⟨k,e,_⟩,j,f,l|z⟩
    · omega
    exact ⟨⟨k,e⟩,z⟩
  rintro ⟨⟨k,e⟩,a⟩
  exact ⟨⟨k,e,.inr a⟩,k+1,by omega,.inr a⟩

theorem consecutive (v : Word) {t : Nat} (a : report (install.row v) t) :
    ∀u,t<u → u<t+524288 → ¬beat (install.row v) u := by
  obtain ⟨⟨k,e⟩,_⟩ := (timing _ _).mp a
  intro u l g b
  obtain ⟨j,f,_⟩ := (output _ _).mp b
  omega

theorem late (v : Word) (cut : Nat) :
    (∃t,cut≤t ∧ t<cut+524288 ∧ report (install.row v) t) ↔ trip (install.row v)=true := by
  constructor
  · rintro ⟨t,_,_,h⟩
    exact ((timing _ _).mp h).2
  intro a
  let k := (cut+453772)/524288
  exact ⟨524288*k+70515,by unfold k;omega,by unfold k;omega,(timing _ _).mpr ⟨⟨k,rfl⟩,a⟩⟩

end Rule30.TrackLyric.Gap
