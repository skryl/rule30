import Rule30.CyclicScanCanalTransfer

/-! The complete pending word and both reads of each occupied
slot occur in the same orbit as the Meter. Translation is constant
during one run and depends on size and the chosen link extension. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open CyclicBank (move beginTape)
open Ruler (frame)

def shift (r m : Nat) := contact (span r m)-147
def view (r : Nat) (v : List Bool) : Row := fun i =>
  (code r).row v (i+shift r (encode v).length)

theorem translated (r : Nat) (v : List Bool) (t : Nat) (i : Int) :
    run (view r v) t i=orbit r v t (i+shift r (encode v).length) := by
  unfold orbit
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    rw [show i-1+shift r (encode v).length=i+shift r (encode v).length-1 by omega,
      show i+1+shift r (encode v).length=i+shift r (encode v).length+1 by omega]

theorem equal (r : Nat) (v : List Bool) (t : Nat) (i : Int)
    (l : Gate.lip (encode v).length+147≤i-↑t) :
    run (view r v) t i=run (board (encode v)) t i := by
  have z : ∀ j≥Gate.lip (encode v).length+147, view r v j=board (encode v) j := by
    intro j hj
    rw [view,encoded,seed,setup,load,if_neg (by unfold shift;omega),board,
      if_neg (by unfold port deadline Gate.lip Gate.write Gate.stage at *;omega),
      show j+shift r (encode v).length+147-contact (span r (encode v).length)=j by
        unfold shift;omega]
  have f := Ruler.same z t (i-↑t) l
  rwa [frame,frame,Int.sub_add_cancel] at f

private theorem gatherEq {α : Type} {f g : Nat → List α} {m i k : Nat}
    (h : ∀ t, t+6+2≤Gate.write m-147 → f t=g t) (l : i+k≤m) :
    gather f m i k=gather g m i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [gather,gather,h (time m i) (by unfold time Gate.write Gate.stage;omega),
      h (time m i+510) (by unfold time Gate.write Gate.stage;omega),ih (by omega)]

theorem fifo (r : Nat) (v : List Bool) :
    let m := (encode v).length
    let x := view r v
    let a := gather (storageAt x m) m 0 m
    let b := gather (outputAt x (odd v)) m 0 m
    a=(dates x m).map (CyclicScan.column x) ∧
    move (beginTape v) v.length=state (odd v) a ∧
    move (state (odd v) a) a.length=state (odd v) b ∧
    move (state (odd v) b) b.length=state (odd v) b := by
  dsimp only
  rw [dates,gather.map]
  have f := CyclicScan.fifo v
  dsimp only at f
  rw [CyclicScan.encoded,dates,gather.map] at f
  have a := equal r v
  have u : 147≤Gate.write (encode v).length := by unfold Gate.write Gate.stage;omega
  have z : 0+(encode v).length≤(encode v).length := by omega
  rw [gatherEq (f:=storageAt (view r v) (encode v).length)
       (g:=storageAt (board (encode v)) (encode v).length) _ z,
    gatherEq (f:=outputAt (view r v) (odd v)) (g:=outputAt (board (encode v)) (odd v)) _ z,
    gatherEq (f:=fun t => (pairDates (view r v) t).map (CyclicScan.column (view r v)))
      (g:=fun t => (pairDates (board (encode v)) t).map
      (CyclicScan.column (board (encode v)))) _ z]
  · exact f
  all_goals
    intro t l
    simp only [pairDates,CyclicScan.column,storageAt,CyclicBank.occupied,outputAt,output]
    repeat rw [a _ _ (by unfold Gate.lip;omega)]
    all_goals split <;> simp only [List.map_cons,List.map_nil,CyclicScan.column]
    all_goals repeat rw [a _ _ (by unfold Gate.lip;omega)]

end Rule30.CyclicScan.Canal
