import Rule30.HiddenTileOakCard

/-! A fixed Queue aperture for every turn. The current return is
selected by the two cells of the current card, using the actual
generated result from the previous raw run. -/
namespace Rule30.HiddenTile.Oak
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Fir (view)
open Difference.Pivot.Port (Card Prepared)
open Ash (period)

def stream (m : Menu) : Guarded.Stream := fun k => turn (m k)
def ground (m : Menu) := Guarded.tape (stream m)
def start (m : Menu) := Guarded.seed (stream m)
def Ready (m : Menu) (k : Nat) (x : Row) := LeftEq x (ground m k)
def state (m : Menu) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => (m k).use (state m s k)
def gate (x : Row) (k : Nat) := run x (period*k)
def tape (x : Row) (k : Nat) := window (gate x k)
def marked (x : Row) (k : Nat) := Cedar.occupied (tape x k)

variable {x y : Row} {m : Menu} {s b : Bool} {k i : Nat}

theorem loaded (m : Menu) (s : Bool) : Ready m 0 (start m s) ∧ start m s 0=s :=
  ⟨fun _ hi => if_pos hi,by simp [start,Guarded.seed]⟩

theorem Ready.covered (g : Ready m k x) : LeftEq x (cover (m k) (drive.make (ground m (k+1)))) :=
  LeftEq.trans g (Guarded.supply (stream m) k)

theorem Ready.card (g : Ready m k x) :
    x (-4)=(m k).first ∧ x (-7)=(!(m k).second) := by
  have h := (menu g.covered).cells
  exact ⟨h.1,h.2.1⟩

theorem Ready.selected (g : Ready m k x) (s : Bool) : Maple.select x 0 s=(m k).use s := by
  rw [Maple.select,Int.zero_sub,Int.zero_sub,g.card.1,g.card.2]
  cases s <;> simp [Card.use,Difference.Pivot.answer]

theorem Ready.window (g : Ready m k x) : Spruce.Window (Oak.window x) ((m k).use (x 0)) :=
  raw g.covered

theorem Ready.emit (g : Ready m k x) :
    LeftEq (out x) (drive.make (ground m (k+1))) ∧
    out x 0=(!((m k).use (x 0))) ∧ out x 1=true := emitted g.covered

theorem home (x : Row) : drive.exit (out x) = run x period := by
  funext i
  rw [Guarded.Tile.exit,Guarded.after,Rotor.Front.shift,Ruler.frame,duration.1,duration.2,
    out_eq,Fir.view_run,←run_add,view]
  congr 1;omega

theorem Ready.next (g : Ready m k x) :
    Ready m (k+1) (run x period) ∧ run x period 0=(m k).use (x 0) := by
  obtain ⟨_,a,b,_⟩ := drive.send g.emit.1 g.emit.2.2
  change LeftEq (drive.exit (out x)) _ at a
  change drive.exit (out x) 0=_ at b
  rw [home] at a b
  rw [action,g.emit.2.1,Bool.not_not] at b
  exact ⟨a,b⟩

theorem advance (x : Row) (i : Nat) : gate x (i+1)=run (gate x i) period := by
  rw [gate,gate,Nat.mul_succ,run_add]

theorem Ready.live (g : Ready m 0 x) (i : Nat) : Ready m i (gate x i) := by
  induction i with
  | zero => exact g
  | succ i ih => rw [advance];exact ih.next.1

theorem Ready.selector (g : Ready m 0 x) (i : Nat) : gate x i 0=state m (x 0) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [advance,(g.live i).next.2,ih,state]

theorem Ready.input (g : Ready m 0 x) (i : Nat) :
    Spruce.Window (tape x i) (state m (x 0) (i+1)) := by
  have p := (g.live i).window
  rwa [g.selector] at p

theorem Ready.event (g : Ready m 0 x) (i : Nat) :
    marked x i ↔ state m (x 0) (i+1)=true :=
  (Cedar.transcript (g.input i) 0).2.2.2.2.2

theorem Ready.carry (g : Ready m 0 x) (i : Nat) :
    Cedar.result (tape x i)=gate x (i+1) 0 := by
  rw [Cedar.result,(g.input i).lastBit,g.selector]

theorem Ready.branch (g : Ready m 0 x) (i : Nat) :
    let v := Maple.select (gate x (i+1)) 0 (Cedar.result (tape x i))
    (∀s,Spruce.reader.parse (tape x (i+1)) 0 [s]=true ↔ s=v) ∧
    tape x (i+1) 29=v ∧ (marked x (i+1) ↔ v=true) := by
  dsimp only
  rw [(g.live _).selected,g.carry,g.selector]
  exact ⟨Cedar.parsed (g.input _),(g.input _).firstBit,g.event _⟩

theorem positions (x : Row) (i : Nat) :
    tape x i 29=run x (period*i+8642) (-7958) ∧
    Cedar.result (tape x i)=run x (period*i+8740) (-7865) := by
  rw [Cedar.result,tape,window,Ash.tape,Ash.arrive,front,gate,
    Fir.view_run,Fir.view_run,Fir.view_run,Fir.view_run,
    ←run_add,←run_add,←run_add,view,view,view,view,view,view]
  constructor <;> congr 1 <;> omega

end Rule30.HiddenTile.Oak
