import Rule30.BobbinRelayRailTwinStagePack
import Rule30.BobbinRelayRailTwinStageFrontLow
import Rule30.BobbinRelayRailTwinStageFrontHigh
import Rule30.BobbinRelayRailTwinStageBackLow
import Rule30.BobbinRelayRailTwinStageBackHigh
import Rule30.BobbinRelayRailTwinStageRaw

/-!
Two independent one-cell choices survive every use of the same record.
The rear counts input b and the front keeps input a available. The first
probe is an ordinary linear-time moving sample. The second still needs
the inverse schedule, so neither theorem is a fixed-site alarm.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

def rate (b : Bool) : Nat := 22+b.toNat
def load (k : Nat) (s : Tape) := copies 2932 record k s
def ray (k : Nat) := 45+2932*k
def stock : Tape := periodic 2932 record

theorem advance {x : Tape} {n i j : Nat} {a b : Bool} (hn : 2≤n)
    (h : Pair x n (marker a) (rear b) i j) (w : Window x n 2932 record) :
    Pair x (n+2932) (marker a) (rear b) (i+132) (j+rate b) := by
  constructor
  · cases a
    · exact FrontLow.active hn h.forward w
    · exact FrontHigh.active hn h.forward w
  · cases b
    · exact BackLow.active h.backward w
    · exact BackHigh.active h.backward w

theorem execute (a b : Bool) (k : Nat) (s : Tape) :
    Pair (frame a b (load k s)) (ray k+1) (marker a) (rear b) (132*k) (rate b*k) ∧
    drop (frame a b (load k s)) (ray k+1)=s := by
  obtain ⟨h,d⟩ := start a b (load k s)
  have e := iterate (k:=k) (s:=s) (w:=record) (l:=2932) (p:=132) (q:=rate b)
    (fun hn p w => advance hn p w) (by decide) h d
  rw [show ray k+1=46+2932*k by unfold ray;omega]
  simpa only [Nat.zero_add] using e

theorem always (a b : Bool) (k : Nat) :
    Pair (frame a b stock) (ray k+1) (marker a) (rear b) (132*k) (rate b*k) := by
  have e := (execute a b k stock).1
  rw [load,stock,fixed] at e
  exact e

theorem literal (a b : Bool) (k : Nat) (l : 0<k) :
    drop (seed a b stock) (ray k+1)=raw stock := by
  have e := (execute a b k stock).2
  rw [load,stock,fixed] at e
  exact suffix (always a b k) (by cases b <;> simp [rate] <;> omega) e

theorem common (a b : Bool) : Repeats (seed a b stock) 2978 2932 :=
  periodic_from ((literal a b 2 (by decide)).trans (literal a b 1 (by decide)).symm)

def whenFront (k : Nat) := 13+(15*(132*k)+1)
def whenRear (k : Nat) := 13+date (ray k+1) (15*(22*k)+13)

theorem readFront (a b : Bool) (k : Nat) :
    Rule30.run (row (seed a b stock)) (whenFront k) (↑(whenFront k)-↑(ray k))=a := by
  have e := front_bit (always a b k).forward
  rw [run_eq,frame,←steps_add,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,whenFront] using e

theorem readRear (a b : Bool) (k : Nat) (l : 0<k) :
    Rule30.run (row (seed a b stock)) (whenRear k) (↑(whenRear k)-↑(ray k))=b := by
  have bound : 22*k≤rate b*k := by cases b <;> simp [rate] <;> omega
  have test : (22*k != rate b*k)=b := by
    cases b
    · exact bne_self_eq_false _
    · exact bne_iff_ne.mpr (show 22*k≠23*k by omega)
  have e : atTime (frame a b stock) (date (ray k+1) (15*(22*k)+13)) (ray k)=b := by
    rw [observe _ _ _ _ (by unfold ray;omega) (by omega),rear_bit (always a b k).backward bound]
    exact test
  rw [run_eq,frame,←steps_add,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,whenRear] using e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
