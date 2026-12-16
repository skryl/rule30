import Rule30.TrackSpanPath

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A finite interval between two all-zero tails. To prepare the
patch, only the fixed header and the initial tape are needed. -/

def start (P w : Word) := edge P (age 0 w)
def stop (P : Word) : Int := (raw (table P)).length+1
def patch (a b : Int) (x : Row) :=
  List.ofFn fun i : Fin (b+1-a).toNat => x (a+↑i.val)

def blank (a : Word → Int) (b : Int) (x : Word → Row) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := a
  data w := patch (a w) b (x w)

theorem interval (a : Word → Int) (b : Int) (x : Word → Row) (w : Word)
    (h : ∀ i, i<a w ∨ b<i → x w i=false) : (blank a b x).row w=x w := by
  funext i
  rw [Encoding.row]
  dsimp only [blank]
  split
  · rename_i l
    rw [h _ (.inl l)]
    simp [Watched.code,Period.read]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show a w+↑(i-a w).toNat=i by omega]
  rename_i l
  simp only [patch,List.length_ofFn] at l
  rw [h _ (.inr (by omega))]
  simp [Watched.code,Period.read]

def code (P : Word) := blank (start P) (stop P) (fun w => (clock P).row (age 0 w))

theorem outside (P w : Word) (i : Int) (h : i<start P w ∨ stop P<i) :
    (clock P).row (age 0 w) i=false := by
  rcases h with l|r
  · exact (visible P _).2 i l
  rw [Clock.fixed _ _ _ (by change (1:Int)≤i;unfold stop at r;omega)]
  exact HeadSplit.above _ _ _ r

theorem encoded (P : Word) (w : Word) :
    (code P).row w=(clock P).row (age 0 w) :=
  interval (start P) (stop P) (fun v => (clock P).row (age 0 v)) w (outside P w)

theorem report (P w : Word) :
    Report P ((code P).row (Weave.input w)) ↔
      Weave.Stops (Track.machine P).compile (false,w) := by
  rw [encoded]
  exact correct P w

end Rule30.TrackSignal.Span
