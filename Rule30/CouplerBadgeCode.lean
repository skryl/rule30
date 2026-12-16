import Rule30.CouplerBadgeClock

/-! One finite installation, common exteriors, with no future
slot, test setting or date among the encoding arguments. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)

variable (P u : Word)

def boot := (clock P).P*epoch u
def offset : Int := 40*↑(boot P u)+20
def base := (clock P).row (epoch u)
def setup := slide (base P u) (-offset P u)
def cap := offset P u+↑P.length+2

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
  rw [setup,slide,base,Clock.row,frame,show (clock P).x=yard P from rfl,←boot]
  rw [back _ _ _ (by unfold offset;omega)]
  congr 1;unfold offset;omega

theorem east (i : Int) (l : cap P u≤i) : setup P u i=false := by
  let j := i+ -offset P u
  have h : (↑P.length:Int)+2≤j := by unfold j;unfold cap at l;omega
  have e : (clock P).d≤j := by change 0≤j;omega
  rw [setup,slide,base]
  rw [(clock P).fixed _ _ e]
  rw [show (clock P).x=yard P from rfl,header _ _ (by change 0≤j at e;exact e),ref]
  exact (Queue.Flare.Focus.room _).2 _ h

private def padded (x : Word → Row) (n : Word → Int) : Encoding where
  left := Queue.Flare.Rounds.left
  right := Watched.code.right
  start _ := 0
  data u := List.ofFn fun i : Fin (n u).toNat => x u i.val

def code (p : CTS.Program) := padded (fun v => setup (panel p v) v) (fun v => cap (panel p v) v)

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

theorem installed (p : CTS.Program) : (code p).row u=setup (panel p u) u :=
  prepared (fun v => setup (panel p v) v) (fun v => cap (panel p v) v) u
    (west (panel p u) u) (east (panel p u) u)

theorem view (n : Nat) (i : Int) :
    run (setup P u) ((clock P).P*n) (i+offset P u+↑((clock P).P*n:Nat))=
      (clock P).row (epoch u+n) i := by
  rw [setup,slideRun,slide,Clock.add,frame,
    show i+offset P u+↑((clock P).P*n:Nat)+ -offset P u=i+↑((clock P).P*n:Nat) by omega]
  rfl

end Rule30.Coupler.Badge
