import Rule30.PentaPathRetry

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

open ForwardLoom.Spur.Walker (advance)
open Observer (Hands clock row)

def selectAt (c : CTS.Program) (w : Word) (n : Nat) (s : Hands) :=
  let P := (board c w).P
  decide (((P*s.elapsed+1+P*skip (3*n) false-1)/quantum c w n)%2=1)

/-- The external reader can use the fixed path as its sole stream.
Its two counters start from the input. -/
def consume (c p : CTS.Program) (w : Word) (f : Nat → Bool) : Nat → Hands
  | 0 => ⟨launch 0 w,limit 0 w⟩
  | n+1 =>
    let s := consume c p w f n
    let t := photo c p w n (selectAt c w n s)
    advance p n s (f t)

/-- Replay the reader with no Rule 30 queries. -/
def dry (c p : CTS.Program) (w : Word) : Nat → Hands
  | 0 => ⟨launch 0 w,limit 0 w⟩
  | n+1 =>
    let s := dry c p w n
    advance p n s (selectAt c w n s)

theorem erase (c p : CTS.Program) (w : Word) (n : Nat) :
    consume c p w (trace (seed c p w)) n=dry c p w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [consume,dry,ih,both]

theorem selected (c p : CTS.Program) (w : Word) (n : Nat) :
    selectAt c w n (clock c p w n)=Observer.bit c p w n := leak ..

theorem matchClock (c : CTS.Program) (h : ∀i,line p w i≠[]) (n : Nat) :
    dry c p w n=clock c p w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : Observer.empty (board c w) (row c w) (clock c p w n) n 0 ≠ true :=
      mt (Observer.vacant c (Observer.ready c p w n) 0).mp (h n)
    rw [dry,ih]
    rw [selected]
    have f : clock c p w (n+1)=Observer.advance p n (clock c p w n)
        (Observer.bit c p w n)
        (Observer.empty (board c w) (row c w) (clock c p w n) n 0) := rfl
    rw [f,Observer.advance,if_neg e]

def query (c p : CTS.Program) (w : Word) (f : Nat → Bool) (n : Nat) :=
  photo c p w n (selectAt c w n (consume c p w f n))

theorem fromLog (c : CTS.Program) (h : ∀i,line p w i≠[]) (n : Nat) :
    query c p w (trace (seed c p w)) n=capture c p w n := by
  rw [query,erase,matchClock c h]
  rfl

end Rule30.Penta.Path
