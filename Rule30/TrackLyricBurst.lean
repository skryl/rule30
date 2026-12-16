import Rule30.TrackLyricInterrupt

/-! A finite calibration of the same oscillator. Listen only in the
second slot. The first delivered beat distinguishes a true interruption
from silence at startup. All following slots retain the stop register. -/
namespace Rule30.TrackLyric.Burst
open Penta.Toll.East.StrikeGrid
open Two.Feedback.Five (Held)
open Memory (stored)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1500

def listen (k : Nat) := decide (k=1)
def stock := Heartbeat.controller.supply listen
def install := Heartbeat.controller.install listen 2 1 (stored false)

theorem repeats : Controller.Repeats listen 2 1 := by
  refine ⟨by decide,fun i l => ?_⟩
  simp [listen,show i≠1 by omega,show i+1≠1 by omega]

def trip (x : Row) := run x 593396 168 && !(run x 593404 165)
def stopped (x : Row) (k : Nat) := if k≤1 then false else trip x

theorem step (x : Row) (k : Nat) :
    stopped x (k+1)=Paired.update (listen k) (stopped x k)
      (run x (524288*k+69108) 168) (run x (524288*k+69116) 165) := by
  by_cases h : k=1
  · subst k
    rw [listen,decide_eq_true rfl,Paired.update,if_pos rfl,Paired.value,
      stopped,stopped,if_neg (by decide),if_pos (by decide),Bool.false_or,trip,
      show 524288*1+69108=593396 by decide,show 524288*1+69116=593404 by decide]
  rw [listen,decide_eq_false h,Paired.update,if_neg (by decide),stopped,stopped]
  by_cases h0 : k=0
  · rw [if_pos (by omega),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (by omega)]

theorem runs {x : Row} (h : Held x (stock 0) (stored false)) (k : Nat) :
    Held (run x (524288*k)) (stock k) (stored (stopped x k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,step,run_add,run_add,run_add]
    exact (Heartbeat.cycle (a:=listen k) (q:=stopped x k) (y:=stock (k+1))
      ⟨ih.base.trans (Heartbeat.controller.assembled listen k),ih.data⟩).2.2.2

theorem built (v : Word) :
    install.row v=Heartbeat.controller.row listen (stored false) v :=
  Heartbeat.controller.built repeats
    (fun k => (runs (Heartbeat.controller.seed listen (stored false) []) k).base) v

theorem east (v : Word) (j : Int) (l : 8≤j) :
    install.row v j=v[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem slot (v : Word) (k : Nat) :
    Held (run (install.row v) (524288*k)) (Heartbeat.load (listen k) (stock (k+1)))
      (stored (stopped (install.row v) k)) := by
  have h : Held (install.row v) (stock 0) (stored false) := by
    rw [built]
    exact Heartbeat.controller.seed listen (stored false) v
  have r := runs h k
  exact ⟨r.base.trans (Heartbeat.controller.assembled listen k),r.data⟩

theorem readings (v : Word) (k : Nat) :
    let x := install.row v
    Window (run x (524288*k+69537)) (!(stopped x (k+1))) ∧
    run x (524288*k+71001) (-881)=stopped x (k+1) := by
  have c := Heartbeat.cycle (slot v k)
  dsimp only
  rw [step,run_add,run_add,run_add,run_add]
  exact ⟨c.2.1,c.2.2.1⟩

theorem pulse (v : Word) (t : Nat) :
    Penta.Toll.East.StrikeGrid.single (install.row v) t ↔ ∃k,t=524288*k+70515 ∧ (k=0 ∨ trip (install.row v)=false) := by
  have h : Window.Tracks (install.row v) (fun k => !(stopped (install.row v) (k+1))) :=
    fun k => (readings v k).1
  rw [Window.equivalent h,Window.allTicks h]
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  by_cases e : k=0
  · simp [stopped,e]
  simp [stopped,e,show ¬k+1≤1 by omega]

theorem terminal (v : Word) (t : Nat) :
    Interrupt.marker (install.row v) t ↔ t=70515 ∧ trip (install.row v)=true := by
  rw [Interrupt.marker,pulse]
  constructor
  · rintro ⟨⟨k,rfl,d⟩,e⟩
    rw [show 524288*k+70515+524774=524288*(k+1)+71001 by omega,
      (readings v (k+1)).2,stopped,if_neg (by omega)] at e
    rcases d with rfl|l
    · exact ⟨rfl,e⟩
    exact False.elim (Bool.false_ne_true (l.symm.trans e))
  rintro ⟨rfl,q⟩
  refine ⟨⟨0,rfl,.inl rfl⟩,?_⟩
  rw [show 70515+524774=524288*1+71001 by decide,(readings v 1).2]
  exact q

end Rule30.TrackLyric.Burst
