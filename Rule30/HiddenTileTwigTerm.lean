import Rule30.HiddenTileTwigLast

/-! Stop after any finite number of equal-duration turns.
Take the selected test of the final two-bit packet through
an ordinary singleton tag move to Elm. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot Test)
open Fir (view)

def fold (f : Feed) (n : Nat) (y : Row) : Nat → Row
  | 0 => y
  | k+1 => make (f n) (fold f (n+1) y k)
def ending (f : Feed) (N : Nat) (p : Test) : Supply :=
  fun n => fold f n (endingPlate p) (N-n)
def Loaded (x : Row) (f : Feed) (N : Nat) (i : Slot) (p : Test) :=
  Aligned x (ending f N p) 0 i
def row (f : Feed) (N : Nat) (i : Slot) (p : Test) := fill (ending f N p 0) i
def finalRow (x : Row) (N : Nat) := Oak.window (dock (orbit x N))

def loss (N : Nat) := 15976*N+7258
def finish (N : Nat) := 23509*N+20300
def centered (x : Row) (N : Nat) := view x (-↑(loss N))
def Recorded (r : Nat → Row) (N : Nat) (b : Bool) :=
  Elm.reports r b ∧ (b=true → Elm.First r (finish N))

variable {x : Row} {f : Feed} {N n k : Nat} {i : Slot} {p : Test}

theorem cover (f : Feed) (p : Test) (h : n+k≤N) : Covers (ending f N p) f n k := by
  intro j l u a _
  rw [ending,ending,show N-j=N-(j+1)+1 by omega,fold]

theorem placed (f : Feed) (N : Nat) (i : Slot) (p : Test) :
    Loaded (row f N i p) f N i p := initial (ending f N p) 0 i

theorem Loaded.last (g : Loaded x f N i p) : Final (orbit x N) (state f 0 i N) p := by
  have q := Aligned.after g (cover (n:=0) (k:=N) f p (by omega))
  rw [Aligned,ending,Nat.zero_add,Nat.sub_self,fold] at q
  exact q

theorem Loaded.result (g : Loaded x f N i p) :
    Raw (finalRow x N) (p (state f 0 i N)) := raw g.last.raw.1

theorem presentation (x : Row) (N : Nat) :
    view (run (dock (orbit x N)) 12965) (-8695)=
      view (run (centered x N) (finish N)) (-8695) := by
  rw [dock,orbit,centered,Fir.view_run,←run_add,Fir.view_run,
    Fir.view_run,←run_add]
  funext j
  simp only [view,loss,finish,duration,shift]
  congr 1
  omega

theorem Loaded.output (g : Loaded x f N i p) :
    Elm.Output (run (centered x N)) (finish N) (p (state f 0 i N)) := by
  rw [Elm.Output,←presentation]
  exact g.last.launch

theorem record {r : Nat → Row} {b : Bool} (g : Elm.Station r (finish N) b) :
    Recorded (Elm.look r (finish N)) N b :=
  ⟨⟨g.breaks (by unfold finish;omega),g.detect,
    fun h => (h ▸ g : Elm.Station r (finish N) false).cold⟩,
    fun h => (h ▸ g : Elm.Station r (finish N) true).first⟩

end Rule30.HiddenTile.Twig
