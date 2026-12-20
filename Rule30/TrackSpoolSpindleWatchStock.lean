import Rule30.TrackSpoolSpindleWatchRun

/-!
The next command is present at initialization. Its inverse uses the
resident letter and number of visits. It is independent of the live
arrival, including a diagnostic change to the arriving cell.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread (Register)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile (Strip)
open HiddenTile.Restart (rewind)
set_option maxHeartbeats 4800000
set_option maxRecDepth 4600

def Stock (x : Row) (r : Int) (v : Nat → Bool) (m : Nat) :=
  ∀i,i<m → x (r-1-↑i)=v i

def prepare (a : Bool) (k : Nat) :=
  rewind (contact a k) 0 (time (k+1))

variable {x : Row} {j r : Int} {a b : Bool} {k d m : Nat} {q : Nat → Nat} {v : Nat → Bool}

theorem recover (h : ∀t,t<d → Strip (frame x t) r 2 (q t))
    (u : Stock x r (rewind q 0 d v) m) : Stock (frame x d) r v m := by
  let y : Row := fun i => if i<r-↑m then rewind q 0 d v (r-i-1).toNat else x i
  have e := Ruler.same (x:=y) (y:=x) (a:=r-↑m) (fun i l => if_neg (by omega))
  have g (t : Nat) (l : t<d) : Strip (frame y t) r 2 (q t) := by
    intro i z
    rw [e _ _ (by omega)]
    exact h _ l _ z
  have w (t s : Nat) (l : t+s=d) :
      ∀i : Nat, frame y t (r-↑i-1)=rewind q t s v i := by
    induction t generalizing s with
    | zero =>
      rw [Ruler.origin,show s=d by omega]
      intro i
      rw [show r-↑i-1=r-1-↑i by omega]
      unfold y
      split
      · rw [show (r-(r-1-↑i)-1).toNat=i by omega]
      exact u _ (by omega)
    | succ t ih =>
      apply HiddenTile.Restart.recover (g t (by omega)) (y:=rewind q (t+1) s v)
      exact ih (s+1) (by omega)
  intro i l
  rw [←e _ _ (by omega),show r-1-↑i=r-↑i-1 by omega,w d 0 rfl]
  rfl

theorem Ready.restored (h : Ready x j a b k) (s : Stock x (j-34) (prepare a k v) m) :
    Stock (frame x (time (k+1))) (j-34) v m :=
  recover h.boundary s

theorem continueHigh {P : Word} (g : X x r b)
    (s : Stock x r (StripPlan.bits (Burst.program true true P))
      (StripPlan.width (Burst.program true true P))) :
    Burst.Ytape x r P.length=Burst.capture P b ∧ Burst.Ztape x r P.length=Burst.result P b :=
  Burst.high (a:=some b) (keep:=true) (P:=P) g s

theorem Ready.high (h : Ready x j a b k) (P : Word)
    (s : Stock x (j-34) (prepare a k (StripPlan.bits (Burst.program true true P)))
      (StripPlan.width (Burst.program true true P))) :
    let y := frame x (time (k+1))
    let e := turn a k ^^ b
    Burst.Ytape y (j-34) P.length=Burst.capture P e ∧
    Burst.Ztape y (j-34) P.length=Burst.result P e :=
  continueHigh h.emit (h.restored s)

end Rule30.TrackSpool.Spindle.Watch
