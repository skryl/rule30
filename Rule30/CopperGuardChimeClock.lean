import Rule30.CopperGuardChimeCode

/-!
A single fixed calibration and stride per cyclic table. The physical
setup uses no bound on future queue lengths or command numbers.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)

variable (p : Program)

def master : Clock where
  x := stock p
  d := 15
  P := scale p
  E := 0
  H := (baseClock p).fixed (2^30)
  B j := (baseClock p).distance (30+j)
  L j := by
    have e := ((baseClock p).change (30+j)).1
    rw [Clock.row,Nat.pow_add,←Nat.mul_assoc] at e
    exact e

theorem loaded : Loaded (master p) p := by
  rw [Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i a b
  rw [List.getElem_ofFn]
  change stock p (15+↑i)=(raw p)[i]
  rw [top p _ (by omega),slide]
  change HeadSplit.header _ (Watched.pack (raw p)) _=(raw p)[i]
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),
      show (15+↑i+(-14)-(1:Int)).toNat=i by omega,Watched.pack_bit,
      List.getElem?_eq_getElem b]
  rfl

def current (w : Word) := Queue.Flare.Focus.age (master p) (age 0 w)

theorem heading (w : Word) : Loaded (current p w) p := by
  have e : Queue.Binary.table (current p w) (raw p).length (current p w).x=
      Queue.Binary.table (master p) (raw p).length (master p).x := by
    unfold Queue.Binary.table
    congr 1
    funext i
    exact (master p).fixed _ _ (by change (15:Int)≤15+↑i.val;omega)
  exact e.trans (loaded p)

def board (w : Word) (r : Nat) : Setup := ⟨p,age 0 w,r⟩
def origin (w : Word) (r : Nat) := (board p w r).row
def field (r t : Nat) (x : Row) := frame (slide x (distance p r)) t

theorem phase (a : Nat) : (master p).row a=view p (2^30*a) := by
  rw [view,Clock.row,Clock.row]
  change frame (stock p) (scale p*a)=frame (stock p) (period p*(2^30*a))
  rw [scale,Nat.mul_assoc]

theorem inverse (x : Row) (i : Int) : slide (slide x (-i)) i=x := by
  funext j
  rw [slide,slide,show j+i+(-i)=j by omega]

theorem installed (w : Word) (r : Nat) :
    slide (origin p w r) (distance p r)=(current p w).x := by
  have e : (current p w).x=view p (2^30*age 0 w) := phase p _
  simp only [e,origin,board,Setup.row,install,inverse]

theorem viewAt (w : Word) (r n : Nat) :
    field p r (distance p n) (origin p w r)=(current p w).row n := by
  rw [field,installed]
  rfl

end Rule30.Copper.GuardChime
