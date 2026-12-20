import Rule30.LampStopQuintWakeRippleEdit
import Rule30.LampStopQuintWakeRippleReport

/-!
Drive a stationary overflow sensor from the *same* installed
addition when a single later sum cell is complemented. Both
outcomes include the original detector history from tick zero.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple.Total.Sensor
open Meet.Filter (translated close AtPort First hit rings)
open Meet.Filter.Shift (edited FirstEdit)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def origin (w : List Digit) : Int := -↑(distance w)-480
def tick (m : Nat) := Meet.date (m+38)+110
def site (n : Nat) (w : List Digit) := 40-origin w+60*↑n
def stop (m n : Nat) (w : List Digit) := Meet.finish m+time w+180*n
def room (m n : Nat) (w : List Digit) := 5*(Meet.finish m+time w)+16≤60*n
def source (m n : Nat) (b c d : Bool) (w : List Digit) :=
  translated (board m b c d w) (origin w) n
def device (m n : Nat) (b c d : Bool) (w : List Digit) :=
  close (stop m n w) (source m n b c d w)

variable {m n : Nat} {w : List Digit}

private theorem move (x : Row) (r : Nat) :
    run (translated x (origin w) n) r=translated (run x r) (origin w) n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext j
    rw [run,ih,step,translated,translated,translated,translated,run,step,
      show origin w-60*↑n+(j-1)=origin w-60*↑n+j-1 by omega,
      show origin w-60*↑n+(j+1)=origin w-60*↑n+j+1 by omega]

private theorem invert (x : Row) :
    flip (translated x (origin w) n) (site n w)=translated (flip x 40) (origin w) n := by
  funext j
  rw [flip,translated,translated,flip]
  have q : site n w=j ↔ 40=origin w-60*↑n+j := by unfold site;omega
  simp only [q]

theorem space (n : Nat) (w : List Digit) : 20<site n w := by unfold site origin;omega
theorem phase (m : Nat) : (tick m+10)%12=0 := by unfold tick Meet.date;omega
theorem bound (m n : Nat) (w : List Digit) :
    tick m+10+(1320+time w+180*n)=stop m n w := by
  unfold tick stop
  rw [Link.time]
  omega

theorem normal (a : 19≤m) (l : room m n w) (b c d : Bool) :
    AtPort (source m n b c d w) (stop m n w) (carry (b ^^ c ^^ d) w) := by
  have q := Total.finish a b c d w
  dsimp only at q
  rw [(input a b c d w).1] at q
  have e : (Meet.finish m+time w)%12=0 := by
    have := clock w
    unfold Meet.finish Meet.duration Meet.date
    omega
  exact Meet.Filter.present (Meet.Filter.transport q e l)

theorem read (a : 19≤m) (b c d : Bool) (w : List Digit) (n : Nat) :
    run (device m n b c d w) (tick m) (site n w)= (b ^^ c ^^ d) := by
  have l := bound m n w
  have z := space n w
  rw [device,Meet.Filter.front (by unfold Meet.Filter.cutoff;omega),
    source,move,translated,show origin w-60*↑n+site n w=40 by unfold site;omega,
    tick,run_add,board]
  exact (Link.Edit.measured (generated a b c d) w).trans (Act.Total.low b c d)

theorem alternate (a : 19≤m) (l : room m n w) (b c d : Bool) :
    AtPort (run (flip (run (source m n b c d w) (tick m)) (site n w)) 10)
      (stop m n w-(tick m+10)) (carry (!(b ^^ c ^^ d)) w) := by
  let q := Act.Total.load (m+39) b c d
  have z := Link.Edit.finish (generated a b c d) w
  rw [Act.Total.low,show 1330+time w=10+(1320+time w) by omega,run_add] at z
  have e : (1320+time w)%12=0 := by have := clock w;omega
  have k : 5*(1320+time w)+16≤60*n := by
    unfold room at l
    rw [Link.time] at l
    omega
  have g := Meet.Filter.present (Meet.Filter.transport z e k)
  rw [source,move,invert,move,
    show stop m n w-(tick m+10)=1320+time w+180*n by have := bound m n w;omega,
    tick,run_add,board]
  exact g

theorem first (a : 19≤m) (l : room m n w) (b c d : Bool) (s : Nat) :
    First (device m n b c d w) s ↔
      2^w.length≤(b ^^ c ^^ d).toNat+operand Prod.fst w+operand Prod.snd w ∧
      s=stop m n w+172 := by
  rw [device,(normal a l b c d).event,overflow]

theorem changed (a : 19≤m) (l : room m n w) (b c d : Bool) (s : Nat) :
    FirstEdit (device m n b c d w) (tick m) (site n w) s ↔
      2^w.length≤(!(b ^^ c ^^ d)).toNat+operand Prod.fst w+operand Prod.snd w ∧
      s=stop m n w+172 := by
  have z := bound m n w
  rw [device,Meet.Filter.Shift.first (normal a l b c d) (by omega) (phase m)
    (space n w) (alternate a l b c d),overflow]

theorem outcomes (a : 19≤m) (l : room m n w) (b c d : Bool) :
    let x := device m n b c d w
    (rings x ↔ carry (b ^^ c ^^ d) w=true) ∧
    ((∃s,hit (edited x (tick m) (site n w)) s) ↔ carry (!(b ^^ c ^^ d)) w=true) := by
  have z := bound m n w
  exact ⟨(normal a l b c d).signal,Meet.Filter.Shift.report (normal a l b c d)
    (by omega) (phase m) (space n w) (alternate a l b c d)⟩

end Rule30.LampStop.Quint.Wake.Ripple.Total.Sensor
