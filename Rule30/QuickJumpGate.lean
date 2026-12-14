import Rule30.QuickJumpReturn

/-!
The transmitting patch moves arbitrarily far to the right.
At the receiver one of two fixed words appears exactly once,
after which the processor takes one of two timings, rejoins, and
continues clocking NAND indefinitely.
-/
namespace Rule30.Quick.Seven.Jump
open Return (Safe)
open Dispatch
open Decade (rewind packed)

def socket (s : Bool) := rewind cap (control s) 0 12
def panel (n : Nat) (s : Bool) := rewind (socket s) schedule 0 (time n)
def initial (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  packed (panel n (positive g)) (word n (select g) a b u)
def route (n : Nat) (s : Bool) (x : Nat) := selectWord s (Decade.word x schedule (time n))
def task (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  route n (positive g) (word n (select g) a b u)
def date (n : Nat) := time n+17
def final (n : Nat) (s : Bool) (x : Nat) := rest (route n s x)

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

structure Arrival (z : Row) (d x : Nat) (b : Bool) : Prop where
  ready : Safe x
  first : Feed.First (Return.start x) 5 b
  quiet : ∀ t, t<d → Clear (run z t)
  arrived : run z d=start x

theorem arrives : Arrival (initial n g a b u) (time n+12) (task n g a b u)
    (Program.value g a b) := by
  have h := prepared n (select g) a b
  have v := source_word n (select g) a b u
  have p := h.payload_word v
  have m := chosen p (positive g)
  rw [valid] at m
  have l := (h.accepts v).final (socket (positive g))
  change run (initial n g a b u) (time n)=_ at l
  refine ⟨m.1,m.2,?_,?_⟩
  · intro t ht
    by_cases e : t<time n
    · exact h.quiet_until v (socket (positive g)) _ e
    rw [show t=time n+(t-time n) by omega,run_add,l]
    exact before p (positive g) cap _ (by omega)
  rw [run_add,l]
  exact (steer p (positive g)).final cap

theorem unique_report (t : Nat) (w : Bool) :
    (detector w).fires (run (initial n g a b u) t) ↔
      t=date n ∧ w=Program.value g a b := by
  have r := arrives n g a b u
  by_cases l : t<time n+12
  · exact iff_of_false (absent (r.quiet _ l) w) (by unfold date;omega)
  let d := time n+12
  rw [show t=d+(t-d) by unfold d;omega,run_add,r.arrived,
    report r.ready r.first]
  unfold date d
  exact and_congr (by omega) Iff.rfl

theorem eventually (w : Bool) :
    (detector w).eventually (initial n g a b u) ↔ w=Program.value g a b := by
  unfold Detector.eventually
  simp only [unique_report,exists_eq_left]

theorem feedback : Branch (run (initial n g a b u) (date n)) (Program.value g a b) := by
  have r := arrives n g a b u
  rw [show date n=(time n+12)+5 by rfl,run_add,r.arrived]
  exact branch r.ready r.first

theorem running :
    run (initial n g a b u) (time n+48)=Decade.row (rest (task n g a b u)) ∧
    Ready (rest (task n g a b u)) := by
  have r := arrives n g a b u
  rw [show time n+48=(time n+12)+36 by rfl,run_add,r.arrived]
  exact terminal r.ready

theorem endless (k : Nat) :
    let t := time n+48+10*(k+1)
    let z := initial n g a b u
    let r := nand (run z (t+1) 3) (run z (t+1) 4)
    run z (t+7) 2=r ∧ run z (t+8) 1=(!r) ∧ run z (t+8) 2=r := by
  dsimp only
  rw [Nat.add_assoc (time n+48),Nat.add_assoc (time n+48),Nat.add_assoc (time n+48),
    run_add _ (time n+48),run_add _ (time n+48),run_add _ (time n+48),(running n g a b u).1]
  exact Decade.live (running n g a b u).2 _

theorem retained {s : Bool} {x y k : Nat} :
    Decade.round (final n s x) k=Decade.round (final n s y) k → x=y := by
  intro e
  exact Decade.unique (Decade.unique (Decade.unique (Decade.injective e)))

end Rule30.Quick.Seven.Jump
