import Rule30.PentaMatchDirect
import Rule30.FlareTidepoolEdited

/-! A shared Tidepool installation for both raw Match sources.
Every head and mask read survives regardless of the secondary date. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 800000
open Queue.Flare
open DoubleRelay.Bobbin.Track
variable {t : Nat}

def data (b : Bool) : Row := fun i => raw b (i-39)
def row (t : Nat) (b : Bool) := Tidepool.install t (data b)
def shift (t : Nat) := Tidepool.start t+39

theorem west (t : Nat) (b c : Bool) (i : Int) (h : i<Tidepool.start t) :
    row t b i=row t c i := Tidepool.common t _ _ _ h

theorem suffix (t : Nat) (b : Bool) (i : Int) (h : 0≤i) :
    row t b (Tidepool.start t+i)=raw b (i-39) := Tidepool.literal t _ _ h

theorem retained (l : Tidepool.Opens t) (b : Bool) (u : Nat) (j : Int) (p : -39≤j-↑u) :
    run (row t b) u (j+shift t)=run (raw b) u j := by
  have g := Tidepool.preserved (data b) l u (j+47) (by omega)
  rw [show j+47+Pin.shift t 6=j+shift t by unfold Pin.shift shift Tidepool.start;omega] at g
  rw [row,g]
  have e : ∀k : Int,-39≤k → Tidepool.input (data b) (k+47)=raw b k := by
    intro k h
    rw [Tidepool.input,if_neg (by omega),if_neg (by omega),data,show k+47-8-39=k by omega]
  clear g
  induction u generalizing j with
  | zero => rw [run,run,e j (by omega)]
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,
      show j+47-1=j-1+47 by omega,show j+47+1=j+1+47 by omega,
      ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]

theorem contact (l : Tidepool.Opens t) (b : Bool) :
    run (row t b) 97120 (97081+shift t)=b := by
  rw [retained l _ _ _ (by decide),same]

theorem preserved (l : Tidepool.Opens t) (b : Bool) (i : Fin 4) :
    run (row t b) (epoch b i.val) (site b i.val+shift t)=
      (tape b i.val).head?.getD false := by
  rw [retained l]
  · exact sample b i
  have : dist i.val≤39 := (show ∀j : Fin 4,dist j.val≤39 by decide) i
  unfold site;omega

theorem writes (l : Tidepool.Opens t) (b : Bool) (i : Fin 2) :
    run (row t b) 64352 (-↑(dist (2+i.val))+64352+shift t)=
      value b (2+i.val) := by
  have a : dist (2+i.val)≤39 :=
    (show ∀j : Fin 2,dist (2+j.val)≤39 by decide) i
  rw [retained l _ _ _ (by omega),actual]
  have f := Veil.measured q 2 (phase b) 2 2 i.val (by decide) i.isLt
  let j : Fin 4 := ⟨2+i.val,by omega⟩
  have g : Veil.mask q 2 (phase b) (2+i.val)=value b (2+i.val) := masks b j
  have t : q.tap (Veil.rank (2+i.val))= -↑(dist (2+i.val)) := taps j
  rw [g,Veil.key_literal,t,stepSize,show 32*Veil.due 2 2 2=64352 by decide +kernel] at f
  exact f

end Rule30.Penta.Match.Tide
