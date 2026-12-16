import Rule30.CouplerCurrent

/-! A constant left background for every input. Translating the
booted moving row by forty times its boot age compensates for
the forty-cell phase advance of the moving frame per tick. -/
namespace Rule30.Coupler.Current
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
set_option maxHeartbeats 80000
set_option maxRecDepth 6200
set_option Elab.async false

open Queue.Flare.Mill (slide slideRun)
open Ruler (frame)
variable (P u : Word)

def epoch := launch 0 (Weave.input u)
def boot := (clock P).P*epoch u
def offset : Int := 40*↑(boot P u)+20
def origin := (clock P).row (epoch u)
def setup := slide (origin P u) (-offset P u)
def endAt := offset P u+↑(raw (prog P)).length+2

theorem back (t : Nat) (i : Int) (l : i+↑t< -1) :
    run (yard P) t i=bit (67+i+39*↑t) := by
  induction t generalizing i with
  | zero =>
    rw [run,(openPin P).1 _ (by omega)]
    congr 1;omega
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show 67+(i-1)+39*↑t=67+i+39*↑t-1 by omega,
      show 67+(i+1)+39*↑t=67+i+39*↑t+1 by omega,Queue.Flare.tick]
    congr 1;omega

theorem west (i : Int) (l : i<0) : setup P u i=bit (47+i) := by
  rw [setup,slide,origin,Clock.row,frame,show (clock P).x=yard P from rfl,←boot]
  rw [back _ _ _ (by unfold offset;omega)]
  congr 1;unfold offset;omega

theorem east (i : Int) (l : endAt P u≤i) : setup P u i=false := by
  let j := i+ -offset P u
  have h : (↑(raw (prog P)).length:Int)+2≤j := by unfold j;unfold endAt at l;omega
  have e : (clock P).d≤j := by change 0≤j;omega
  rw [setup,slide,origin]
  rw [(clock P).fixed _ _ e]
  rw [show (clock P).x=yard P from rfl,header _ _ (by change 0≤j at e;exact e),ref]
  exact (Queue.Flare.Focus.room _).2 _ h

private def padded (x : Word → Row) (n : Word → Int) : Encoding where
  left := Queue.Flare.Rounds.left
  right := Watched.code.right
  start _ := 0
  data u := List.ofFn fun i : Fin (n u).toNat => x u i.val

def encode := padded (setup P) (endAt P)

private theorem prepared (x : Word → Row) (n : Word → Int) (u : Word)
    (h : ∀i<0,x u i=bit (47+i)) (k : ∀i≥n u,x u i=false) :
    (padded x n).row u=x u := by
  funext i
  rw [Encoding.row]
  dsimp only [padded]
  split
  · rename_i l
    rw [h i l]
    simp only [Queue.Flare.Rounds.left,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn]
    exact Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show ((i-0).toNat:Int)=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [k _ (by omega)]
  simp [Watched.code,Period.read]

theorem installed : (encode P).row u=setup P u :=
  prepared (setup P) (endAt P) u (west P u) (east P u)

theorem place (n : Nat) (i : Int) :
    run (setup P u) ((clock P).P*n) (i+offset P u+↑((clock P).P*n:Nat))=
      (clock P).row (epoch u+n) i := by
  rw [setup,slideRun,slide,Clock.add,frame,
    show i+offset P u+↑((clock P).P*n:Nat)+ -offset P u=i+↑((clock P).P*n:Nat) by omega]
  rfl

end Rule30.Coupler.Current
