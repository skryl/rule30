import Rule30.BobbinEchoFilm

/-! Six scheduled milestones and a common delay increment that leaves all six prefixes intact. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def delay (n : Nat) := 34833+2048*n
def ordinal : Fin 6 → Nat := fun k => match k.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 10
  | 4 => 11
  | _ => 14
def lag : Fin 6 → Nat := fun k => match k.val with
  | 0 => 0
  | 1 => 13
  | 2 => 0
  | 3 => 13
  | 4 => 21
  | _ => 21
def rank : Fin 6 → Nat := fun k => match k.val with
  | 0 => 4
  | 1 => 11
  | 2 => 4
  | 3 => 11
  | 4 => 15
  | _ => 15
def offset : Fin 6 → Nat := fun k => match k.val with
  | 0 => 2
  | 1 => 8
  | 2 => 0
  | 3 => 0
  | 4 => 3
  | _ => 0
def date : Fin 6 → Nat := fun k => match k.val with
  | 0 => 131328
  | 1 => 4719360
  | 2 => 4722432
  | 3 => 9692928
  | 4 => 278390528
  | _ => 289400576
def code : Fin 6 → Nat := fun k => match k.val with
  | 0 => 433542797550563581
  | 1 => 433542797493082528
  | 2 => 433542797382652080
  | 3 => 433542797394458373
  | 4 => 433542797394457970
  | _ => 433542797394457602
def index (k : Fin 6) := 21-lag k
def raw (k : Fin 6) := (code k).testBit (index k)
def stamp (k : Fin 6) := date k + 19*2^24 - 306323712
def loc (n : Nat) (k : Fin 6) := site (delay n) (date k) (lag k)

theorem limit (n : Nat) : due (delay n)=306323712+16777216*n := by
  rw [(Crossing.appointment _).1]
  unfold delay
  omega

theorem timeShift (n : Nat) (k : Fin 6) :
    due (delay n)+stamp k=date k+16777216*(n+19) := by
  rw [limit,stamp]
  omega

theorem symbols (k : Fin 6) :
    lag k≤21 ∧ rank k=ordinal k+1+offset k ∧
    raw k=decide (k.val<4) ∧ date k<306323712 := by
  decide +revert +kernel

theorem sorted (j k : Fin 6) (l : j.val<k.val) : date j<date k := by decide +revert +kernel

theorem width (k : Fin 6) : index k<59 := by unfold index;omega

theorem endpoint (k : Fin 6) : front 21+↑(index k)=front (lag k) := by
  have := (symbols k).1
  unfold front index
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
