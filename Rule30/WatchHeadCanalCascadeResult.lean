import Rule30.WatchHeadCanalCascadeChange

/-! The same slow 16-bit signature occurs at three first
contacts, but its successor depends on more eastern data.
The ordinary regenerative packet takes over after the sixth. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
open Packet
open Meter.Thirteen
open Meter.Thirteen.Two (Data)
open Meter.Thirteen.Link (bearing near)
open Meter.Thirteen.Split (Aligned halt bell)

def Station (x : Row) (b : Int) (t w : Nat) :=
  First x b t ∧ Has (run x t) (b+1) 16 w

variable {x : Row} {n : Nat} {p q : Data}

theorem Start.repeated (h : Start x n all all) :
    let b := bearing n
    Station x (b-41) 298 0x5edb ∧ Station x (b-82) 700 0x5edb ∧
    Station x (b-123) 946 0x5edb ∧ Station x (b-164) 1348 0x947b ∧
    Station x (b-205) 1724 0x1adb ∧
    ∀j : Nat,let d := b-246-41*↑j
             let t := 1853+129*j
             First x d t ∧ Pulse (run x t) d := by
  have r : Route x (bearing n) delays := h.route
  refine ⟨r.passage (j:=0) (h:=⟨298,0x5edb⟩) rfl,
    r.passage (j:=1) (h:=⟨402,0x5edb⟩) rfl,r.passage (j:=2) (h:=⟨246,0x5edb⟩) rfl,
    r.passage (j:=3) (h:=⟨402,0x947b⟩) rfl,r.passage (j:=4) (h:=⟨376,0x1adb⟩) rfl,?_⟩
  intro j
  have v := r.further j
  dsimp only at *
  rw [show (delays.length)=6 by rfl,
    show bearing n-41*↑(6+j:Nat)=bearing n-246-41*↑j by omega] at v
  exact v

theorem Start.bypass (h : Start x n all all) :
    let y := copy x n
    (∀i<48,y i=run x i) ∧ run x 48 (bearing n-1)=true ∧
    y 48=trial (run x 48) (bearing n-1) false ∧
    (∀i,y (48+i)=run (y 48) i) ∧
    Cycle.Miss y (1711+1677*n) ∧ Cycle.Miss (run x) (1711+1677*n+13*81) := by
  refine ⟨fun i l => by rw [copy,if_pos l],h.bit,rfl,resumed x n,?_,?_⟩
  · rw [show 1711+1677*n=fastTime n+8 by unfold fastTime;omega]
    exact h.changed
  rw [show 1711+1677*n+13*81=arrival n true all by
    simp [arrival,extra,slow,all];omega]
  exact h.miss

theorem Start.result (h : Start x n p q) :
    Aligned (run (near x (bearing n))) p ∧
    run x 48 (bearing n-1)=selected p q ∧
    ((∃i,Cycle.alarm (run x) i) ↔ halt p) ∧
    (halt p → Cycle.Miss (run (near x (bearing n))) (bell p.1) ∧
      Link.Report (run x) (laps n p.1 q) ∧ Cycle.Miss (run x) (arrival n p.1 q)) ∧
    (¬halt p → Link.Quiet (run x)) := by
  refine ⟨h.localRow.agree,h.bit,?_⟩
  rw [Split.outcome]
  rcases p with ⟨a,b⟩
  cases b
  · exact ⟨iff_of_false (fun ⟨i,v⟩ => h.negative.2.2 i v) Bool.false_ne_true,
      fun f => False.elim (Bool.false_ne_true f),fun _ => h.negative⟩
  have t := h.localRow.sent a
  dsimp only at t
  rw [h.localRow.genuine] at t
  exact ⟨iff_of_true ⟨_,h.miss.2.2.2.1⟩ rfl,
    fun _ => ⟨t.2,h.report,h.miss⟩,fun f => False.elim (f rfl)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
