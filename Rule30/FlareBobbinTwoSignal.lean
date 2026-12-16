import Rule30.FlareBobbinTwoPins

/-! The upper entrance shields all live inputs by tick 38. Every exhausting input loses a high at the proved date on the stationary column. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- These dates check the output only. No date appears in the installation. -/
def waits (q : Digit) (j : Item) :=
  if q=1 then
    match j.val with
    | 7 => 11
    | 8 => 13
    | 9 => 20
    | 11 => 115
    | 23 => 25
    | _ => 3
  else 3

def test (q : Digit) (j : Item) :=
  if expects q j then Rounds.waits Rounds.due (waits q j) (high q j)
  else Rounds.shut (high q j)

private theorem verified : ∀ q : Digit,∀ j : Item,test q j=true := by decide +kernel

variable (n : Nat) (q : Digit) (j : Item)

theorem trigger (h : drains (init q j)) :
    Rounds.waits Rounds.due (waits q j) (high q j)=true := by
  have f := verified q j
  rwa [test,if_pos ((classified q j).mp h)] at f

theorem block (h : ¬drains (init q j)) :
    Rounds.shut (high q j)=true := by
  have f := verified q j
  rwa [test,if_neg (fun e => h ((classified q j).mpr e))] at f

theorem shielded (h : ¬drains (init q j)) :
    Rounds.Protected (run (board n q j) 38) (n+2) 10 := by
  have v := Rounds.closes (rest n q j).ready.armed (highTop n q j) (block q j h)
  rw [upper,←run_add] at v
  exact v

theorem silent (h : ¬drains (init q j)) : ¬rings (board n q j) := by
  have z := Rounds.silent (rest n q j).ready.armed (highTop n q j) (block q j h)
  rintro ⟨i,p⟩
  by_cases v : i≤29
  · exact (socket n q j).quiet v p
  exact z ⟨i-29,by rw [upper,←run_add,Nat.add_sub_of_le (by omega)];exact p⟩

theorem spatial (h : drains (init q j)) :
    first (board n q j) (11*waits q j+84+26*n) := by
  have v := Rounds.alarm (rest n q j).ready.armed (highTop n q j) (trigger q j h)
  rw [show 11*waits q j+84+26*n=29+(11*waits q j+11+flightTime (n+1)) by
    unfold flightTime;omega]
  exact v.shift (fun i l => (socket n q j).quiet (by omega))

theorem breaks (h : drains (init q j)) :
    Column.Heartbeat.breaks (board n q j) (11*waits q j+83+26*n) := by
  rw [Column.Heartbeat.first_miss (socket n q j).rest.ready.armed,
    show 11*waits q j+83+26*n+1=11*waits q j+84+26*n by omega]
  exact spatial n q j h

theorem fixed : drains (init q j) ↔ Column.detects (board n q j) := by
  rw [Column.equivalence (socket n q j).rest.ready.armed]
  exact ⟨fun h => ⟨_,(spatial n q j h).1⟩,fun p =>
    Classical.byContradiction (fun h => silent n q j h p)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two
