import Rule30.HiddenTileWillowVeto

/-! Locations in the unshifted, finite installation. In particular,
the veto is on the raw positive contact, at its actual date. -/
namespace Rule30.HiddenTile.Willow
open Fir (view)
open Rotor.Front.Pair.Compass.Queue
open Birch (At)

def register (n k : Nat) : Int := ↑(center n)-192*↑k
def slot (x : Row) (n k : Nat) := view (run x (416*k)) (register n k)
def launch (x : Row) (n k : Nat) := view (run x (416*k+136)) (register n k-244)
def terminalRow (x : Row) (n : Nat) := Oak.window (dock (slot x n n))

variable {ps qs : List Job} {q : Job} {i : Slot} {p : Test} {x : Row}

theorem live (qs : List Job) (i : Slot) (p : Test) :
    Loaded (view (board qs i p) (center qs.length)) i qs p := by
  rw [original]
  exact initial ..

theorem actual (x : Row) (n k : Nat) :
    slot x n k=atTurn (view x (center n)) k := by
  funext j
  rw [slot,atTurn.actual,Fir.view_run,view,view,view,register]
  congr 1
  omega

theorem atLaunch (x : Row) (n k : Nat) :
    launch x n k=observe (atTurn (view x (center n)) k) := by
  funext j
  rw [launch,before,Fir.view_run,view,view,view,register]
  congr 1
  omega

theorem coordinates (x : Row) (n k : Nat) :
    launch x n k 32=run x (416*k+136) (register n k-212) ∧
    run (launch x n k) 98 125=run x (child k) (↑(center n)+place k) := by
  rw [launch,Fir.view_run,←run_add,view,view,register,place,child]
  constructor <;> congr 1 <;> omega

theorem stored (ps qs : List Job) (i : Slot) (p : Test) :
    let y := slot (board (ps++qs) i p) (ps++qs).length ps.length
    y 4=older (eval ps i) ∧ y 7=newer (eval ps i) := by
  dsimp only
  rw [actual]
  exact On.stored (live (ps++qs) i p)

theorem report (ps : List Job) (q : Job) (qs : List Job) (i : Slot) (p : Test) :
    let y := launch (board (ps++q::qs) i p) (ps++q::qs).length ps.length
    Event y q.datum ∧ (occupied y ↔ q.datum=true) := by
  dsimp only
  rw [atLaunch]
  exact On.report (live (ps++q::qs) i p)

theorem contacts (ps : List Job) (q : Job) (qs : List Job) (i : Slot) (p : Test) (h : q.datum=true) :
    let y := launch (board (ps++q::qs) i p) (ps++q::qs).length ps.length
    At reader y 0 0 [] 0 32 ∧ At reader y 49 3 [] 98 125 ∧
      ¬reader.Mark 2 1 (Ruler.frame (Mast.flip y 32) 98) := by
  dsimp only
  rw [atLaunch]
  have g := (On.after (live (ps++q::qs) i p)).start.ready
  rw [h] at g
  exact ⟨g.writerSite,g.childSite,g.veto⟩

theorem finalRow (qs : List Job) (i : Slot) (p : Test) :
    let y := terminalRow (board qs i p) qs.length
    Spruce.Window y (p (eval qs i)) ∧ (Cedar.occupied y ↔ p (eval qs i)=true) := by
  dsimp only [terminalRow]
  rw [actual]
  exact (live qs i p).last.raw

theorem resultAt (qs : List Job) (i : Slot) (p : Test) :
    let x := board qs i p
    (Elm.alarm (run x) ↔ Cedar.occupied (terminalRow x qs.length)) ∧
    (Elm.detector.eventually x ↔ Cedar.occupied (terminalRow x qs.length)) := by
  dsimp only
  rw [(finalRow qs i p).2]
  exact ⟨(measured qs i p).1.1,(measured qs i p).1.2.1⟩

end Rule30.HiddenTile.Willow
