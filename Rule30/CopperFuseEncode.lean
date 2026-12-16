import Rule30.CopperFuseRead

/-! The finite physical patch depends on n alone apart from two independent
literal input sites. The first absent extension symbol defaults to zero. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
open Flag (detector tested Match captured)
open Queue.Binary (parse Move)
open Flag (Reads Contains shape decoded)
set_option maxRecDepth 4096
def edge (q : Setup) := west q-41*11
def width (q : Setup) := (roof q-edge q).toNat
def index (w : Word) := if w.length%7=1 then (w.length-92)/14 else (w.length-74)/7
def choose (w : Word) := setup (index w)
def selectA (w : Word) := (w.drop (stage (index w))).headD false
def selectB (w : Word) := (w.drop 6).headD false

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := edge (choose w)+1
  data w := List.ofFn fun i : Fin (width (choose w)) =>
    start (choose w) (selectA w) (selectB w) (edge (choose w)+1+↑i.val)

theorem phaseZero (q : Setup) (a b : Bool) :
    Queue.Tower.Sentry.Canal.Lower (start q a b) (edge q) 0 :=
  (Coupler.downstream (left q a b) 11).phase (by decide)

theorem assembled (w : Word) :
    encoding.row w=start (choose w) (selectA w) (selectB w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤edge (choose w)
  · rw [if_pos (by omega),Queue.Tower.Sentry.Canal.wall_read]
    have z := phaseZero (choose w) (selectA w) (selectB w) (edge (choose w)+1-i-1).toNat
    rw [show edge (choose w)-↑(edge (choose w)+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show edge (choose w)+1+↑(i-(edge (choose w)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width] at a
  rw [support (choose w) (selectA w) (selectB w) i (by omega)]
  simp [Period.read]

variable (n : Nat) (a b : Bool)

theorem indexInput : index (input n a b)=n := by
  rw [index,lengthInput,stage,pass]
  cases a <;> simp <;> split <;> omega

theorem selectInput : selectA (input n a b)=a ∧ selectB (input n a b)=b ∧
    ((input n a b).drop 5).headD false=(!b) := by
  rw [selectA,indexInput,input,←lengthStem n b,List.drop_left]
  constructor
  · cases a <;> rfl
  cases b <;> exact ⟨rfl,rfl⟩

theorem installed : encoding.row (input n a b)=start (setup n) a b := by
  rw [assembled,choose,indexInput,(selectInput n a b).1,(selectInput n a b).2.1]

theorem encodedPin (u v : Bool) (i : Int) (h : i≠pin (setup n)) (g : i≠pin (setup n)-2) :
    encoding.row (input n a b) i=encoding.row (input n u v) i := by
  rw [installed,installed,start,start,if_neg h,if_neg g,if_neg h,if_neg g]

theorem bits :
    encoding.row (input n a b) (pin (setup n))=
      ((input n a b).drop (stage n)).headD false ∧
    encoding.row (input n a b) (pin (setup n)-2)=
      ((input n a b).drop 5).headD false := by
  have h := (selectInput n a b).1
  rw [selectA,indexInput] at h
  rw [installed,h,(selectInput n a b).2.2]
  exact initialPair ..

end Rule30.Copper.Fuse
