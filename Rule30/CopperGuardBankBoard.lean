import Rule30.CopperGuardBankClock

/-!
For a literal initial word the cut is the first generated index,
given by its length. The mounted clocks always have the same
program and period. No lookup of the answer is used in the mount.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Queue.Binary (age)
open Pulse (Word)
open Ruler (frame)

def cut (t w : Word) := ray t w.length
def seed (t w : Word) := Copper.plug (original t w) (cut t w) (tick t)
def port (t w : Word) := Copper.port (cut t w) (tick t)
def west (t w : Word) := port t w-41*↑(tick t)

variable (t w : Word)

theorem east : cut t w≤0 := by
  change 0-↑((clock t).distance (w.length+1))≤(0:Int)
  omega

theorem above (i : Int) (h : cut t w≤i) : seed t w i=original t w i :=
  Copper.upper _ _ _ _ _ h

theorem header (i : Int) (h : 0≤i) : seed t w i=base t i := by
  rw [above _ _ _ (Int.le_trans (east t w) h)]
  exact (clock t).fixed _ _ h

theorem stable (i : Int) (h : 0≤i) : frame (seed t w) (period t) i=seed t w i := by
  rw [Ruler.same (header t w) _ _ h,returns _ _ h,header _ _ _ h]

theorem mounted :
    Coupler.Panel (run (seed t w) (tick t)) (port t w) ∧
    run (seed t w) (tick t) (port t w+31)=frame (original t w) (tick t) (cut t w) :=
  Copper.fit _ _ _

theorem left : Canal.Lower (seed t w) (west t w) 4 :=
  Copper.rewound (mounted t w).1.1

def sender : Clock where
  x := seed t w
  d := 0
  P := period t
  E := age 0 w
  B j := Copper.locate (seed t w) 0 (west t w) (period t*2^j)
  H := stable t w
  L j := Copper.found (left t w) (by have := east t w;unfold west port Copper.port;omega)
    (dyad t j)

theorem loaded : Queue.Binary.Loaded (sender t w) (program t) := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h a
  rw [List.getElem_ofFn]
  change seed t w (0+↑i)=_
  rw [header _ _ _ (by omega),base,if_neg (by omega),
    show ((0:Int)+↑i).toNat=i by omega,List.getElem?_eq_getElem a]
  rfl

theorem tap : (sender t w).tap (w.length+1)=cut t w := by
  have h := (clock t).front (bias t+age 0 w) (w.length+1)
  rw [(clock t).add] at h
  exact ((sender t w).change _).unique (GuardMeet.transfer h
    (fun i l => above t w i (Int.le_of_lt l)))

theorem position : cut t w+↑(tick t)=port t w+31 := by unfold port Copper.port;omega

theorem atTime (i : Int) :
    (sender t w).row (delay t) i=run (seed t w) (tick t) (i+↑(tick t)) := rfl

variable {t} {x y : Word} {b : Bool}

theorem contact (e : t=x++b::y) :
    run (seed t (input x)) (tick t) (port t (input x)+31)=b := by
  rw [(mounted ..).2,cut,size,bit e]

theorem actual (e : t=x++b::y) :
    let c := sender t (input x)
    c.row (delay t) (c.tap (index x+1))=b := by
  have z := tap t (input x)
  rw [size] at z
  dsimp only
  rw [z,atTime,position,contact e]

end Rule30.Copper.GuardBank
