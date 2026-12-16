
import Rule30.CopperGuardPromptQuiet
import Rule30.CopperChannel
import Rule30.WatchHeadCanalNeedleReject

/-!
A signed clock displacement. In the negative half it gives
the permanently protected western signal. A positive offset
can put a fixed receiver ahead of a genuine generated head.
-/
namespace Rule30.Copper.GuardPier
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
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

variable (p : Program) (a : Nat) (i : Int)

def load := slide (run (stock p) (distance p a)) i
def endAt := 15+(raw p).length

theorem column (t : Nat) (k : Int) :
    run (load p a i) t k=run (stock p) (distance p a+t) (k+i) := by
  rw [load,slideRun,slide,run_add]

theorem quiet (l : i≤0) (t : Nat) :
    run (load p a i) (t+11) 0=run (load p a i) t 0 := by
  obtain ⟨g,b⟩ := clean p
  rw [column,column,(g.protected b _).1 _ (by change _<6;omega),
      (g.protected b _).1 _ (by change _<6;omega)]
  exact same (by omega)

theorem blank (k : Int) (l : ↑(endAt p)<k) : stock p k=false := by
  unfold endAt at l
  rw [top p k (by omega),slide]
  exact HeadSplit.above _ _ _ (by omega)

theorem startup (t : Nat) (l : ↑(distance p a+t+endAt p)<i) :
    run (load p a i) t 0=false := by
  have e := (Pulse.dark (blank p) (distance p a+t)).2
    (i-↑(distance p a+t)) (by omega)
  rw [column,Int.zero_add]
  rwa [frame,Int.sub_add_cancel] at e

theorem fromClock {m u : Nat} (s : distance p a+u=period p*m) :
    run (load p a (↑(period p*m))) u=view p m := by
  funext k
  rw [column,s]
  rfl

theorem reset {a t : Nat} {i : Int} (e : ↑(distance p a+t)=i) :
    run (load p a i) t=frame (stock p) (distance p a+t) := by
  funext k
  rw [column,←e]
  rfl

end Rule30.Copper.GuardPier
