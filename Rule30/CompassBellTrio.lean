import Rule30.CompassBellTrioDelay

/-!
At a qualified instruction one site gives the complete local
status and hence the input to the next program decision. The
site is fixed over the three readings, and changes between
commands. The external qualification of each start is essential.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Trio
open Plan (Target)
open Pulse (Word)
open CTS (initial next halted)
open Ruler (frame)

def samples (p : Target) (w : Word) (n : Nat) :=
  line (input p w) (clock (radius p w) (input p w) n)

theorem visit (p : Target) (w : Word) (n : Nat) :
    let c := iterateSource next (initial p.prog w) n
    samples p w n=status (decide (c.phase=p.mark)) c.tape.head? := by
  dsimp only
  obtain ⟨j,a,v⟩ := invariant p w n
  rw [samples,←physical,v,command,a,armed]

theorem reading (p : Target) (w : Word) (n : Nat) :
    let c := iterateSource next (initial p.prog w) n
    head (samples p w n)=c.tape.head? ∧ (marked (samples p w n)=true ↔ p.marked c) := by
  rw [samples,←physical]
  exact state (invariant ..)

theorem halt (p : Target) (w : Word) :
    (∃ n, samples p w n=(false,false,false)) ↔ Halts next halted (initial p.prog w) := by
  apply exists_congr
  intro n
  rw [visit,halted]
  cases (iterateSource next (initial p.prog w) n).tape with
  | nil => simp [status]
  | cons b t => cases b <;> simp [status]

theorem mark (p : Target) (w : Word) :
    (∃ n, samples p w n=red) ↔ Halts next p.marked (initial p.prog w) := by
  apply exists_congr
  intro n
  rw [visit,Target.marked]
  cases (iterateSource next (initial p.prog w) n).tape with
  | nil => simp [status,red]
  | cons b t => cases b <;> simp [status,red]

theorem synchronized {p : Target} {z t n : Nat} {w : Word}
    {a : Duet.Slot p} {d : Sync.Desk p}
    (g : Sync.Visit p z ((code p z).row w) n t a d) :
    let v := line ((code p z).row w) (32*t+Sync.wait z a.odd d.tail.odd)
    let c := iterateSource next (initial p.prog w) n
    head v=c.tape.head? ∧ (marked v=true ↔ p.marked c) := by
  dsimp only
  rw [←physical,Ruler.add]
  change head (port (Sync.view z a.odd d.tail.odd (HeadPilot.q.after _ t)))=_ ∧
    (marked (port (Sync.view z a.odd d.tail.odd (HeadPilot.q.after _ t)))=true ↔ _)
  rw [←g.row.1]
  obtain ⟨j,q,rfl,rfl⟩ := g.state
  have r := afterShift p z j (iterateSource next (initial p.prog w) n).tape
  dsimp only [Sync.desk,Duet.slot]
  rw [r,(decode ..).1,(decode ..).2,armed,decide_eq_true_eq,Target.marked,q]
  exact ⟨rfl,Iff.rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Trio
