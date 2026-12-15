import Rule30.HiddenTileTwigVeto

/-! Physical sites on the finite board. Relative to the start
of each turn, the writer and child times are fixed even though
the raw Queue move has different durations on zero and one. -/
namespace Rule30.HiddenTile.Twig
open Fir (view)
open Willow (Slot Test older newer)
open Birch (At)
open Spruce (reader)

def register (N k : Nat) : Int := ↑(center N)-15976*↑k
def slot (x : Row) (N k : Nat) := view (run x (23509*k)) (register N k)
def launch (x : Row) (N k : Nat) := view (run x (23509*k+15977)) (register N k-15245)
def terminal (x : Row) (N : Nat) := Oak.window (dock (slot x N N))
def value (x : Row) (N k : Nat) := Cedar.result (launch x N k)

variable {f : Feed} {N k : Nat} {i : Slot} {p : Test}

theorem actual (x : Row) (N k : Nat) : slot x N k=orbit (view x (center N)) k := by
  funext j
  rw [slot,orbit,shift,duration,Fir.view_run,view,view,view,register]
  congr 1;omega

theorem atLaunch (x : Row) (N k : Nat) :
    launch x N k=window (view x (center N)) k := by
  funext j
  rw [launch,window,read.actual,orbit,shift,duration,Fir.view_run,←run_add,Fir.view_run]
  simp only [view,register]
  congr 1;omega

theorem coordinates (x : Row) (N k : Nat) :
    launch x N k 29=run x (23509*k+15977) (register N k-15216) ∧
    value x N k=run x (23509*k+16075) (register N k-15123) := by
  rw [value,launch,Cedar.result,Fir.view_run,←run_add,view,view]
  constructor <;> congr 1 <;> omega

theorem stored (h : k≤N) (f : Feed) (i : Slot) (p : Test) :
    let s := slot (board f N i p) N k
    s 4=older (state f 0 i k) ∧ s 7=newer (state f 0 i k) := by
  dsimp only
  rw [actual,original]
  exact Aligned.stored (placed f N i p) (cover f p (by omega))

theorem writer (h : k<N) (f : Feed) (i : Slot) (p : Test) :
    Raw (launch (board f N i p) N k) (older (state f 0 i k)) := by
  rw [atLaunch,original]
  exact raw (Aligned.command (placed f N i p) (cover f p (by omega))).1

theorem contacts (h : k<N) (a : Cedar.occupied (launch (board f N i p) N k)) :
    let y := launch (board f N i p) N k
    At reader y 0 0 [] 0 29 ∧ At reader y 49 3 [] 98 122 ∧
      run (Mast.flip y 29) 98 122=false ∧
      ¬reader.Mark 2 1 (Ruler.frame (Mast.flip y 29) 98) := by
  dsimp only
  rw [atLaunch,original] at a ⊢
  exact Aligned.contacts (placed f N i p) (cover f p (by omega)) a

theorem feedback (r : Rules) (h : k+2<N) (i : Slot) (p : Test) :
    let x := board (compile r) N i p
    Raw (launch x N (k+2)) (r (k+1) (value x N (k+1)) (value x N k)) := by
  dsimp only [value]
  simp only [atLaunch,original]
  have e := Aligned.generated (placed (compile r) N i p) (cover (k:=k+3) (compile r) p (by omega))
  rwa [Nat.zero_add] at e

theorem lastRaw (f : Feed) (N : Nat) (i : Slot) (p : Test) :
    Raw (terminal (board f N i p) N) (p (state f 0 i N)) := by
  rw [terminal,actual,original]
  exact (placed f N i p).result

theorem resultAt (f : Feed) (N : Nat) (i : Slot) (p : Test) :
    let x := board f N i p
    (Elm.alarm (run x) ↔ Cedar.occupied (terminal x N)) ∧
    (Elm.detector.eventually x ↔ Cedar.occupied (terminal x N)) := by
  dsimp only
  rw [(lastRaw f N i p).2.2.2.2]
  exact ⟨(measured f N i p).1.1,(measured f N i p).1.2.1⟩

end Rule30.HiddenTile.Twig
