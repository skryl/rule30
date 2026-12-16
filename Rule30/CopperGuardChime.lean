import Rule30.CompassQueueFlareMillMotion
import Rule30.CompassQueueFlareShield
import Rule30.CompassQueueFlareFocusOrigin
import Rule30.CompassQueueBinaryPath
/-!
A moving Queue clock on a reference with a permanent stationary
heartbeat. The entire eastern raw program is free.
-/
namespace Rule30.Copper.GuardChime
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

open Queue.Flare.Focus (train orderOf)
open Queue.Flare (deep interior)
open Center.Reverse (word)

variable (p : Program)

def header := (train (raw p)).seed
def stock : Row := fun i =>
  if i<6 then Queue.Flare.bit (12+i) else
  if i<14 then (176:Nat).testBit (i-6).toNat else header p (i-14)

theorem clean : Socket (stock p) 0 ∧ stock p (terminal 0)=true := by
  have f (i : Int) (a : 6≤i) (b : i<14) : stock p i=(176:Nat).testBit (i-6).toNat := by
    rw [stock,if_neg (by omega),if_pos b]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i h
    change i<6 at h
    rw [stock,if_pos h]
    exact same (by unfold gate;omega)
  · change word (stock p) 6 7=48
    simp only [word]
    repeat' rw [f _ (by decide) (by decide)]
    decide
  · rw [f _ (by decide) (by decide)]
    decide

theorem pulse (t : Nat) :
    run (stock p) (t+11) 0=run (stock p) t 0 := by
  obtain ⟨a,b⟩ := clean p
  rw [(a.protected b _).1 0 (by decide),(a.protected b _).1 0 (by decide)]
  exact same (by omega)

theorem base : Base (stock p) (-108) 47 := by
  intro i h
  rw [stock,if_pos (by omega)]
  exact same (by omega)

theorem top (i : Int) (h : 14≤i) : stock p i=slide (header p) (-14) i := by
  rw [stock,if_neg (by omega),if_neg (by omega),slide]
  congr 1

def degree := orderOf (raw p)
def period := 2^degree p

theorem upper (i : Int) (h : 14≤i) : frame (stock p) (period p) i=stock p i := by
  rw [Ruler.same (top p) _ _ h,top p _ h,frame,slideRun,slide,slide,
    show i+↑(period p)+(-14)=i+(-14)+↑(period p) by omega]
  have e : period p=(train (raw p)).period := (Queue.Flare.Focus.power (raw p)).symm
  rw [e]
  exact (train (raw p)).ready _ (show (0:Int)≤i+(-14) by omega)

def baseClock : Clock where
  x := stock p
  d := 15
  P := period p
  E := 0
  H i h := upper p i (by omega)
  B j := (15-inspect (-108) (2^(degree p+j))).toNat
  L j := by
    have g := interior (-108) (2^(degree p+j))
    rw [show period p*2^j=2^(degree p+j) by rw [Nat.pow_add];rfl,
      show 15-↑(15-inspect (-108) (2^(degree p+j))).toNat=
        inspect (-108) (2^(degree p+j)) by omega]
    exact (base p).changed _

end Rule30.Copper.GuardChime
