import Rule30.TagRelayApexBraidKey0
import Rule30.TagRelayApexBraidKey1
import Rule30.TagRelayApexBraidKey2
import Rule30.TagRelayApexBraidKey3
import Rule30.TagRelayApexBraidKey4
import Rule30.TagRelayApexBraidPort
import Rule30.TagRelayApexPeriod
import Rule30.TagRelayApexBeaconStream

/-! Five recurring landings implement every command of Bobbin on
0ab00. Each cyclic cursor has its own dictionary. Every dictionary
has the same literal head site in the travelling message. -/
namespace Rule30.TagRelay.Apex.Braid
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view)
open Rule30.Packet (Has)

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

def label (k : Fin 5) (s : Role) : Nibble :=
  [[10,2,8,7,14,0,9,12,5], [15,13,9,6,7,1,11,3,5],
   [12,3,1,4,13,14,8,4,5], [10,7,3,15,9,14,0,15,5],
   [10,2,15,14,7,9,12,14,5]][k.val]![s.val]!
def key (k : Fin 5) : Finish :=
  match k with
  | 0 => Key0.finish
  | 1 => Key1.finish
  | 2 => Key2.finish
  | 3 => Key3.finish
  | _ => Key4.finish
def spins (k : Fin 5) := if k=4 then 14 else if k=3 then 12 else 9
def program : Stream.Program := fun n => (key (slot n)).command (spins (slot n))
def clock := Stream.clock program
def control := Stream.tape program
def position (s : Role) (n : Nat) := label (slot n) (role s n)
def Prepared (x : Row) (s : Role) := Ready x (control 0) (label 0 s)
def date (k : Fin 5) := 3522+10*distance (spins k)
def origin (k : Fin 5) : Int := ↑(distance (spins k))-1182

theorem enter (a b : Bool) : Port.value a b=label 0 (entry a b) := by
  cases a <;> cases b <;> rfl

theorem step (k : Fin 5) (s : Role) :
    ((key k).command (spins k)).state (label k s)=label (slot (k.val+1)) (advance k s) := by
  decide +revert +kernel

theorem complete (k : Fin 5) (s t : Role) :
    label k s=label k t ↔ contents k s=contents k t := by decide +revert +kernel

theorem bit (k : Fin 5) (s : Role) :
    (message (label k s)).testBit 2=(contents k s).head?.getD false := by decide +revert +kernel

theorem empty (k : Fin 5) (s : Role) :
    label k s=5 ↔ contents k s=[] := by decide +revert +kernel

theorem bounded (k : Fin 5) (s : Role) : (contents k s).length≤13 := by decide +revert +kernel

theorem repeats : Echo.Repeats program 5 := by
  intro n
  have e : slot (5+n)=slot n := Fin.ext (show (5+n)%5=n%5 by omega)
  rw [program,program,e]

theorem regular : Beacon.regular false program := by
  intro n
  apply Beacon.finish
  change spins (slot n)≤15
  exact (by decide +kernel : ∀k : Fin 5,spins k≤15) _

theorem correct (s : Role) (n : Nat) :
    Stream.state program (label 0 s) n=position s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Stream.state,ih,position,position,role]
    have v := step (slot n) (role s n)
    rw [slot_step] at v
    exact v

variable {s : Role} {x y : Row} {a b : Bool}

theorem start (h : Port.Dock x (control 0) a b) : Prepared (run x 346) (entry a b) := by
  rw [Prepared,←enter]
  exact h.send

theorem execute (g : Prepared x s) (n : Nat) :
    Ready (run x (clock n)) (control n) (position s n) := by
  rw [←correct]
  exact Stream.resume g n

theorem ready (g : Prepared x s) (n : Nat) :
    Ready (run x (clock n)) ((key (slot n)).issue (spins (slot n)) (control (n+1)))
      (position s n) := by
  have h := execute g n
  exact ⟨h.base.trans (Stream.installed program n),h.word⟩

theorem arrived (g : Prepared x s) (n : Nat) :
    Has (run x (clock n+date (slot n))) (origin (slot n)) 38 (message (position s n)) := by
  rw [run_add]
  have v := (message_at (ready g n) (far _)).2
  simpa only [Has,view,Int.zero_add] using v

theorem head (g : Prepared x s) (n : Nat) :
    run x (clock n+date (slot n)) (origin (slot n)+2)=(queue s n).head?.getD false := by
  rw [←identity,←bit]
  exact ((arrived g n) 2 (by decide)).symm

theorem alarm (g : Prepared x s) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=clock n+2109 ∧ queue s n=[] := by
  rw [Beacon.stream g regular]
  simp only [correct,position,empty,identity,clock]

end Rule30.TagRelay.Apex.Braid
