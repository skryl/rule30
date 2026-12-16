import Rule30.DoubleTapePentRadixCommandsContact
import Rule30.DoubleTapePentRadixSevenSix

/-! A high command normally executes exactly once per scan. Compare
interrupting its production to interrupting its execution. The first
alarm is one return earlier when production is suppressed. Both
reports cover all intervening ticks and windows across the edit. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands.Rotation
open Seven (splice)
open Seven.Six (Reports)

def writeVeto (x : Row) (k : Nat) :=
  splice x (clearOutput (orbit x k) (cursor (k+1))) k (writeDate (cursor (k+1)))
def commandVeto (x : Row) (k : Nat) :=
  splice x (low (orbit x k) (cursor k)) k (date (cursor k))

variable {x z : Row} {k a d : Nat}

theorem Live.writeRestart (g : Live x) (k : Nat) :
    Station.Restart x (clearOutput (orbit x k) (cursor (k+1))) k
      (writeDate (cursor (k+1))) (returning (cursor (k+1))) (stream rules) 0 4 := by
  exact ⟨g,fun t => (g.quiet t).1,g.suppressed k,
    (by decide : ∀r : Index,writeDate r+returning r=period) _,
    (by decide : ∀r : Index,returning r≤9063) _⟩

theorem Live.commandRestart (g : Live x) (k : Nat) :
    Station.Restart x (low (orbit x k) (cursor k)) k
      (date (cursor k)) (remaining (cursor k)) (stream rules) 0 4 :=
  ⟨g,fun t => (g.quiet t).1,consumed (g.ready k),
    (by decide : ∀r : Index,date r+remaining r=period) _,
    (by decide : ∀r : Index,remaining r≤9063) _⟩

theorem forever (n r : Nat) : state (Station.maps (stream rules)) n 4 r=4 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [state,ih];rfl

theorem reports (g : Station.Restart x z k a d (stream rules) 0 4) :
    Reports (splice x z k a) (k+1) := by
  intro t
  have e : (∃r,t=anchor (k+1+r) ∧ state (Station.maps (stream rules)) (k+1) 4 r=4) ↔
      ∃r,k+1≤r ∧ t=anchor r := by
    constructor
    · rintro ⟨r,u,_⟩
      exact ⟨k+1+r,by omega,u⟩
    rintro ⟨r,u,w⟩
    exact ⟨r-(k+1),by rw [Nat.add_sub_of_le u];exact w,forever _ _⟩
  exact ⟨(g.vertical t).trans e,(g.spatial t).trans e⟩

theorem Live.absent (g : Live x) (k : Nat) (r : Index) :
    Issued (writeVeto x k (period*(k+1)+date r)) (place r) (suffix r) false := by
  rw [writeVeto,(g.writeRestart k).after]
  exact emptyScan (g.suppressed k) r

theorem Live.sameWest (g : Live x) (k : Nat) (r : Index) (j : Int) (l : j<place r) :
    writeVeto x k (period*(k+1)+date r) j=run x (period*(k+1)+date r) j := by
  rw [writeVeto,(g.writeRestart k).after,run_add]
  exact (west (g.suppressed k) r j l).trans (west (g.ready (k+1)) r j l).symm

theorem Live.veto (g : Live x) (k : Nat) :
    let q := cursor (k+1)
    let t := period*(k+1)+date q
    run x (period*k+writeDate q) (writePlace q)=true ∧
    Issued (run x t) (place q) (suffix q) true ∧
    Issued (writeVeto x k t) (place q) (suffix q) false ∧
    Reports (writeVeto x k) (k+1) ∧ Reports (commandVeto x (k+1)) (k+2) := by
  have h := g.contact (k+1) (cursor (k+1))
  have w := g.writer k (cursor (k+1))
  rw [beq_self_eq_true] at h w
  exact ⟨w,h,g.absent k _,reports (g.writeRestart k),reports (g.commandRestart (k+1))⟩

theorem experiment :
    ∃e : Encoding,
      let x := e.row [true]
      Live x ∧ (∀t,¬found x t ∧ ¬detector.fires (run x t)) ∧
        (∀k r, Rule30.Packet.Has (run x (period*k+date r)) (place r-18) 19 366651 ↔ cursor k=r) ∧
        ∀k, Reports (writeVeto x k) (k+1) ∧ Reports (commandVeto x (k+1)) (k+2) := by
  obtain ⟨e,h⟩ := installation program
  have g : Live (e.row [true]) := h _
  exact ⟨e,g,fun t => ⟨(g.quiet t).1,(g.quiet t).2.1⟩,g.high,
    fun k => (g.veto k).2.2.2⟩

end Rule30.HiddenTile.Holly.Home.Radix.Commands.Rotation
