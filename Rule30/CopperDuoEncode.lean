import Rule30.CopperDuoContact

/-! A length-only setup. The last two input bits change just their separate pins. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs snoc sizePairs)
open Pad (program first second)
open Equal (pin roof west)

def edge (q : Setup) := west q-41*9
def width (q : Setup) := (roof q-edge q).toNat
def index (w : Word) := (w.length-11)/4
def choose (w : Word) := setup (index w)
def selectA (w : Word) := (w.reverse.drop 1).headD false
def selectB (w : Word) := w.reverse.headD false

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := edge (choose w)+1
  data w := List.ofFn fun i : Fin (width (choose w)) =>
    start (choose w) (selectA w) (selectB w) (edge (choose w)+1+↑i.val)

theorem phaseZero (q : Setup) (a b : Bool) :
    Queue.Tower.Sentry.Canal.Lower (start q a b) (edge q) 0 :=
  (Coupler.downstream (left q a b) 9).phase (by decide)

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

theorem installed : encoding.row (input n a b)=start (setup n) a b := by
  have h : selectA (input n a b)=a := by simp [selectA,input]
  have g : selectB (input n a b)=b := by simp [selectB,input]
  rw [assembled,choose,h,g]
  rw [show index (input n a b)=n by rw [index,sizeInput,count,repeats];omega]

theorem encodedPin (u v : Bool) (i : Int) (h : i≠pin (setup n)) (g : i≠pin (setup n)-2) :
    encoding.row (input n a b) i=encoding.row (input n u v) i := by
  rw [installed,installed,start,start,if_neg h,if_neg g,if_neg h,if_neg g]

theorem literal : encoding.row (input n a b) (pin (setup n))=a ∧
    encoding.row (input n a b) (pin (setup n)-2)=(!b) := by
  rw [installed];exact initial ..

end Rule30.Copper.Duo
