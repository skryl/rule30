import Rule30.BobbinGuardScale
import Rule30.BobbinGuardGrowth
import Rule30.ForwardLoomBobbinDrive

/-! One wait on the negative physical installation starts every
compiled computation in any prescribed finite length range.
All launches have the right source phase, the same fixed clock
and the same unedited physical seed. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open QueueVeto.Compare (Board)
open QueueVeto.Bobbin (rate speed)
open Queue.Fast (Clock raw shape)
open Queue.Binary (Loaded age elapsed Move parse)
open Queue.Flare.Focus.Path (state live)
open Fifo.Lace (Pairs same)
open Fifo.Lace.Return (input row board installed)
open Fifo (compiled)
set_option Elab.async false
set_option maxRecDepth 12000

def clock (u : Pairs) := (board u).clock (input u)
def date (u : Pairs) (n : Nat) := rate*((clock u).E+n)
def sample (u : Pairs) (n : Nat) : Row :=
  fun i => run (row u) (date u n) ((board u).point (date u n) i)
def pos (u : Pairs) (j : Nat) (v : Word) := rank j (Width u j) (compiled v)
def time (u : Pairs) (j : Nat) (v : Word) := start (clock u) j (Width u j) (compiled v)
def Trial (u : Pairs) (j : Nat) (v : Word) :=
  Insert (clock u) source (input u) j (pos u j v) (time u j v) (compiled v) ∧
    pos u j v%5=0

variable {u : Pairs} {v w : Word} {j n i m : Nat}

theorem observed (u : Pairs) (n : Nat) : sample u n=(clock u).row n := by
  funext i
  rw [sample,installed,Board.physical,clock,Board.row_eq]
  rfl

theorem table (u : Pairs) : Loaded (clock u) source := (board u).table _

theorem lives (g : ¬same u) (i : Nat) : Queue.Flare.Focus.Path.live source (input u) i :=
  fun j _ => (Fifo.Lace.Return.quietGrowth u g j).2.1

theorem short (v : Word) : (compiled v).length≤10*v.length+21 := by
  rw [compiled,Fifo.load.length,Fifo.codeLength]
  have : v.count true≤v.length := List.count_le_length
  omega

theorem aligned (z : Window u j) :
    pos u j v%5=0 := by
  have x : (j+Width u j)%5=4 := congrArg Fin.val z.2.1
  rw [pos,rank]
  rw [compiled,Fifo.load.length]
  omega

theorem trial (g : ¬same u) (z : Window u j) (l : (compiled v).length≤Width u j) :
    Trial u j v := by
  refine ⟨inserted ((board u).initialAge _) (lives g _) ?_ l,aligned z⟩
  change Width u j+3≤Width u (j+1)
  rw [←expansion z]
  omega

theorem bundle (g : ¬same u) (N : Nat) :
    ∃ j,N<j ∧ Window u j ∧ ∀ v,v.length≤N → Trial u j v := by
  obtain ⟨j,e,r,h⟩ := growth g (10*N+21)
  exact ⟨j,by omega,h,fun v l => trial g h (by have := short v;omega)⟩

theorem located (a : Trial u j v) :
    Located (clock u) (CTS.initial source (compiled v)) (pos u j v) (time u j v) :=
  origin a.1 a.2

theorem inside (a : Trial u j v) :
    Board.commandAt (input u) j<date u (time u j v) ∧
      date u (time u j v)<Board.commandAt (input u) (j+1) :=
  ⟨Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left a.1.1 _) speed,
   Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left a.1.2.1 _) speed⟩

theorem offPath (g : ¬same u) (a : Trial u j v) (i : Nat) :
    date u (time u j v)≠Board.commandAt (input u) i := by
  intro f
  have z : time u j v=elapsed source (input u) i :=
    Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left speed f)
  exact excluded (table u) ((board u).initialAge _) (lives g _) a.1 (lives g _) z

theorem accepted (a : Trial u j v) (i : Nat) (y : Word) :
    parse (clock u) (raw source).length (sample u (time u j v)) i y=true ↔
      pos u j v=i ∧ y=compiled v := by
  rw [observed]
  exact parsed a.1 _ _

theorem actual (a : Trial u j v) (r : Walk (clock u) source (time u j v) i m)
    (k : Nat) (y : Word) :
    parse (clock u) (raw source).length (sample u m) k y=true ↔
      pos u j v+i=k ∧ y=line source (compiled v) i := by
  rw [observed]
  exact command (table u) (located a) r _ _

theorem timing (a : Trial u j v) :
    Walk (clock u) source (time u j v) i m ↔
      Queue.Flare.Focus.Path.live source (compiled v) i ∧
        (clock u).E+m=2^pos u j v*age i (line source (compiled v) i) :=
  scaled (table u) (located a)

theorem stop (a : Trial u j v) :
    Dead (clock u) source (time u j v) ↔ ∃ i,line source v i=[] :=
  (termination (table u) (restart a.1 a.2)).trans (Fifo.equivalent _)

end Rule30.ForwardLoom.Bobbin.Guard
