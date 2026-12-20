import Rule30.LampStopPlatePilotEntry

/-! Force the status high at any entry after a zero prefix.
This eliminates every alarm at every time, even through an
arbitrarily long remaining run of unlit symbols. -/
namespace Rule30.LampStop.Plate.Pilot
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live patch shift patchShift patchAfter patchOnly)
set_option Elab.async false
set_option maxHeartbeats 3000000

def index (k : Nat) := decide (k%2=1)
def start (P : Word) (k : Nat) := 216*(pitch P*k)+elapsed (index k)
def time (P : Word) (k : Nat) := start P k+194
def pos (P : Word) (k n : Nat) :=
  site ((post (index k)).length+(4*capacity P+(2+5)+(pitch P*n+4)))
def set (x : Row) (P : Word) (k n : Nat) := patch x (time P k) (pos P k n)

variable {P w a : Word} {b : Bool}

theorem addr (P : Word) (k : Nat) (b : Bool) (w : Word) :
    pos P k w.length=site (rest P (index k) b w).length := by
  rw [rest,remaining,body,List.length_append,List.length_append,List.length_append,
    List.length_append,List.length_append,paintSize,size,length,packSize]
  rfl

theorem beginAt (h : clear a) (P : Word) (b : Bool) (w : Word) :
    Live (run ((code P).row (a++b::w)) (start P a.length)) (state false)
      (1::rest P (index a.length) b w) := by
  have q := arm (zeroPrefix h P (b::w))
  rw [←run_add,show finalIndex false a=index a.length by rw [finalIndex,Bool.false_xor];rfl] at q
  exact q

theorem writes (h : clear a) (P : Word) (b : Bool) (w : Word) :
    let x := (code P).row (a++b::w)
    let t := time P a.length
    let j := pos P a.length w.length
    run x (t-2) j=false ∧ run x (t-1) j=false ∧ run x t j=false := by
  have q := liveBit (beginAt h P b w)
  dsimp only at *
  rw [←run_add,←run_add,←run_add,←addr P a.length b w] at q
  rw [time,show start P a.length+194-2=start P a.length+192 by omega,
    show start P a.length+194-1=start P a.length+193 by omega]
  exact q

theorem switch (h : clear a) (P : Word) (b : Bool) (w : Word) :
    let y := set ((code P).row (a++b::w)) P a.length w.length
    Live (y (start P a.length+216)) (stateBit false) (rest P (index a.length) b w) := by
  have q := after (beginAt h P b w)
  dsimp only
  rw [set,time,addr P a.length b w]
  have e := congrFun (patchShift ((code P).row (a++b::w)) 194
      (site (rest P (index a.length) b w).length) (start P a.length)) 216
  rw [shift] at e
  rw [e]
  exact q

theorem force (h : clear a) (P : Word) (b : Bool) (w : Word) (t : Nat) :
    ¬pulse.fires (set ((code P).row (a++b::w)) P a.length w.length t) := by
  by_cases early : t<start P a.length
  · have bound : t<date P (a++b::w).length := by
      have v := width (index a.length)
      unfold start elapsed at early
      rw [date,Plate.width,List.length_append,List.length_cons,Nat.mul_add (pitch P),Nat.mul_succ (pitch P)]
      have p : 9≤pitch P := by unfold pitch;omega
      omega
    rw [set,patch,if_pos (by unfold time;omega),Plate.train]
    exact fun e => Nat.not_le_of_lt bound e.1
  by_cases mid : t<start P a.length+216
  · rw [set,time,addr P a.length b w,←Nat.add_sub_of_le (Nat.le_of_not_lt early)]
    have s := prior (beginAt h P b w) (t-start P a.length) (by omega)
    rw [path,←patchShift,shift] at s
    exact s
  have a' := ends P (index a.length) b true w
  have q := (switch h P b w).alarm a' (t-(start P a.length+216))
  have drop : scan (index a.length) (mode (index a.length) true) (b::w)≠2 := by
    rw [Ne,silent]
    cases index a.length <;> simp [mode,stateBit]
  rw [set,←patchAfter _ _ _ _ (by unfold time;omega),shift,Nat.add_sub_of_le (by omega),
    decide_eq_false drop] at q
  exact fun g => Bool.false_ne_true ((q.mp g).2.2)

end Rule30.LampStop.Plate.Pilot
