import Rule30.FourRows

/-!
Changing the second write at tick 108 has two different effects.
The early branch has already committed to its timing. The late
branch follows the replacement bit. Both preserve the higher tape.
-/
namespace Rule30.Four
open Packet Plan.Packed Stride
open Diamond (Digits borrow)
open Forward (put)
open Forward.Cert (edited edit)

namespace Timer
def before := parse "13333333333331333133333331331331333"
def after (v w : Bool) :=
  if v then
    parse "33333333333333333333333333331333313333333333333313333333333333133133133313333331331"
  else if w then
    parse "1133333331333333333333333333333113333333333333333333333333333333333133333"
  else
    parse "133333333333133313331333333331333333333333333333333333331331331333133333333"

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1024

def seen (a v : Bool) := evolve (block a v) 93

theorem clock (v w : Bool) :
    elapsed before=93 ∧ 93+elapsed (after v w)=lag v := by decide +revert +kernel

theorem snapshot (a v : Bool) :
    checkSteps (seen a v) 828 956 (block a v) before=true := by
  decide +revert +kernel

theorem fixed (a v w : Bool) :
    checkSteps (join 1 500 (code a) 8) 504 828 (edit (seen a v) 823 w)
      (after v w)=true := by decide +revert +kernel
end Timer

def changed (u v : Bool) (p : Digits) (w : Bool) :=
  put (run (seed u v p) 108) (-17) w

def select (u v w : Bool) := if u then w else v

theorem early_held (v : Bool) (p : Digits) (w : Bool) :
    Ready (run (changed false v p w) (lag v-93)) (-433+↑(lag v)) true p := by
  have h : Staged (run (seed false v p) 15) (-433) v p := staged false v p
  have z := sound h.window (Timer.snapshot _ _)
  rw [(Timer.clock v w).1,← run_add] at z
  have a := edited z 823 w
  change Has (changed false v p w) (-840) 828 (edit (Timer.seen (p 0) v) 823 w) at a
  have e := sound a (Timer.fixed _ _ _)
  have speed : elapsed (Timer.after v w)=lag v-93 := by
    have := (Timer.clock v w).2;omega
  rw [speed,show (-840:Int)+↑(lag v-93:Nat)= -433+↑(lag v)-500 by
    have := (Timer.clock v w).2;omega] at e
  have pair := Has.split (n:=500) (m:=4) (a:=code (p 0)) (b:=8) e
  constructor
  · rw [show (-433:Int)+↑(lag v)= -433+↑(lag v)-500+↑(500:Nat) by omega]
    exact pair.2
  intro k
  cases k with
  | zero => exact pair.1
  | succ k =>
    have t := h.finish.tape (k+1)
    rw [← run_add,show 15+lag v=108+(lag v-93) by cases v <;> decide,
      run_add] at t
    intro i hi
    rw [t i hi]
    apply light_cone
    intro j l g
    change j≤ -433+↑(lag v)-500*(↑(k+1)+1)+↑i+↑(lag v-93:Nat) at g
    change i<500 at hi
    have : lag v≤324 := by cases v <;> decide
    rw [changed,put,if_neg (by omega)]

theorem corrected (u v : Bool) (p : Digits) (w : Bool) :
    let t := beginAt u (select u v w)
    Ready (run (changed u v p w) (t-108)) (-448+↑t) true p := by
  cases u
  · have e := early_held v p w
    change Ready (run (changed false v p w) (15+lag v-108)) (-448+↑(15+lag v:Nat)) true p
    simpa only [show 15+lag v-108=lag v-93 by omega,
        show (-448:Int)+↑(15+lag v:Nat)= -433+↑(lag v) by omega] using e
  · change Ready (run (changed true v p w) (beginAt true w-108)) (-448+↑(beginAt true w)) true p
    unfold changed
    rw [← next_choice,← run_add,show 108+(beginAt true w-108)=beginAt true w by
      cases w <;> decide]
    exact launch true w p

theorem corrected_orbit (u v : Bool) (p : Digits) (w : Bool) (k : Nat) :
    let y := select u v w
    Ready (run (changed u v p w) (time u y k-108)) (index u y k)
      (borrow p true k) (fun i => p (i+k)) := by
  intro y
  have h := (corrected u v p w).run valid k
  rw [carried,show reader.position (-448+↑(beginAt u (select u v w))) k=index u y k by
    change (-448:Int)+↑(beginAt u y)+↑k*((324:Int)-500)=index u y k
    unfold index time edge clock;omega] at h
  have le : 108≤beginAt u y := by rw [delay];omega
  rw [show time u y k-108=beginAt u y-108+clock k by unfold time;omega,run_add]
  exact h

end Rule30.Four
