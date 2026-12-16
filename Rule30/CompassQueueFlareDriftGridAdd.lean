import Rule30.CompassQueueFlareDriftGridEffect

/-! The same flip on an ordinary high launches a new wave from the command row. The subscript q can be smaller than the remaining distance of a pending request. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Center.Reverse (word)
open Packet (Has)
variable {a : Int} {k : Nat}

def Blank (x : Row) (q : Nat) := Base x (edge q+9) 139
def Pending (x : Row) (j q : Nat) :=
  (∀s<date j,trace x 2 s=clock s) ∧ Blank (run x (date j)) q

theorem unmarked (j q : Nat) : Pending bare j q := by
  refine ⟨fun _ _ => Mill.Socket.neutral _,?_⟩
  intro i l
  rw [Mill.Socket.orbit];exact same (by unfold date edge shift;omega)

theorem drive.room (h : drive x n) (l : j+q<n) : Pending x j q := by
  refine ⟨fun _ u => h.first.1 _ (by unfold date at *;omega),?_⟩
  have f := (h.panel (by omega : j≤n)).1
  intro i e
  rw [f _ (by unfold edge shift at *;omega)]
  exact same (by unfold edge shift Flare.phase;omega)

theorem Blank.high (h : Blank x q) : x (point q)=true := by
  rw [h _ (by unfold point edge;omega),same (j:=131) (by unfold edge point;omega)]
  decide

theorem Blank.seed (h : Blank x q) :
    Panel 9 (Copy.flip x (point q)) (edge q) 130 [20] := by
  have u : Has x (edge q) 9 22 := by
    have g : ∀i : Fin 9,(22:Nat).testBit i.val=bit (130+↑i.val) := by decide
    intro i l
    rw [h _ (by omega),g ⟨i,l⟩]
    exact same (by simp;omega)
  constructor
  · intro i l
    rw [Copy.flip,if_neg (by unfold edge at l;unfold point;omega),h _ (by omega)]
    exact same (by omega)
  rw [show point q=edge q+1 by unfold edge point;omega,flipped,Cut.packedWord u];decide

theorem Blank.launch (h : Blank x q) : Wave (Copy.flip x (point q)) (site (33*q)) 17 := by
  rw [Wave,show center (site (33*q)) 17=edge q by unfold edge shift center site;omega]
  refine ⟨h.seed.1.phase (by decide),?_⟩
  rw [←Port.shrink _ _ 9 5 (by decide),List.mem_singleton.mp h.seed.2];decide

theorem Pending.impact (h : Pending x j q) : Hit (after x j q) (date (j+q)) := by
  have c : clock (date (j+q))=true ∧ clock (date (j+q)-1)=false := by
    rw [clock,clock,same (i:=40+39*↑(date (j+q))) (j:=40+39*50) (by unfold date;omega),
      same (i:=40+39*↑(date (j+q)-1:Nat)) (j:=40+39*49) (by unfold date;omega)]
    decide
  refine ⟨?_,?_,c.1,by unfold date;omega,c.2⟩
  · intro t l
    rw [after,splice]
    split
    next b => exact h.1 _ b
    next b =>
      rw [trace,edit]
      have u := h.2.launch.run (t-date j)
      by_cases a : t=date (j+q)-1
      · rw [show clock t=false by rw [a];exact c.2]
        exact Column.contact u (by unfold flightTime;unfold date at *;omega)
      rw [Column.incoming u (by unfold flightTime;unfold date at *;omega),Column.idle,clock]
      exact same (by unfold Column.offset site date;unfold date at b;omega)
  rw [after,splice,if_neg (by unfold date;omega),trace,edit]
  exact Column.contact (h.2.launch.run _) (by unfold flightTime date;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
