import Rule30.CopperEqualWrites

/-! The finite patch depends only on length except for the literal
copy of the second input bit. No other part of either background
or the preparation changes. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass

open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs writes abundant snoc sizePairs flag)
open Pad (program first second)

def edge (q : Setup) := west q-41*9
def width (q : Setup) := (roof q-edge q).toNat
def index (w : Word) := (w.length-301)/2
def choose (w : Word) := setup (index w)
def select (w : Word) := (w.drop 1).headD false

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := edge (choose w)+1
  data w := List.ofFn fun i : Fin (width (choose w)) =>
    start (choose w) (select w) (edge (choose w)+1+↑i.val)

theorem phaseZero (q : Setup) (b : Bool) :
    Queue.Tower.Sentry.Canal.Lower (start q b) (edge q) 0 :=
  (Coupler.downstream (left q b) 9).phase (by decide)

theorem assembled (w : Word) :
    encoding.row w=start (choose w) (select w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤edge (choose w)
  · rw [if_pos (by omega),Queue.Tower.Sentry.Canal.wall_read]
    have z := phaseZero (choose w) (select w) (edge (choose w)+1-i-1).toNat
    rw [show edge (choose w)-↑(edge (choose w)+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show edge (choose w)+1+↑(i-(edge (choose w)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width] at a
  rw [support (choose w) (select w) i (by omega)]
  simp [Period.read]

variable (n : Nat) (b : Bool)

theorem installed : encoding.row (input n b)=start (setup n) b := by
  rw [assembled,choose,show select (input n b)=b from rfl]
  rw [show index (input n b)=n by rw [index,sizeInput,count,writes];omega]

theorem encodedPin (i : Int) :
    encoding.row (input n false) i=
      (encoding.row (input n true) i ^^ decide (i=pin (setup n))) := by
  rw [installed,installed,oneCell]

theorem literal : encoding.row (input n b) (pin (setup n))=b := by
  rw [installed,initial]

end Rule30.Copper.Equal
