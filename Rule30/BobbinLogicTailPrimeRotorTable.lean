import Rule30.BobbinLogicTailPrimeRotorPost

/-!
An unbounded input count 5*q. The stationary strobe first goes low on
sample q. At that exact instant, a fixed 25-cell interval simultaneously
gives the truth tables of every two-input Boolean function applied to
the low two bits of q. The same passive supply works for all inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor.Table
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 24000

variable {x : Tape} {n i q m : Nat}

def pin (f : Fin 16) : Nat :=
  ([2,6,24,21,20,18,9,22,4,3,5,0,7,10,1,19] : List Nat)[f.val]!

theorem inside : ∀f,pin f<25 := by decide +kernel

private theorem leading : ∀r : Fin 4,
    Horizon.check (56*r.val) (bits 16) (36*r.val) signal 0 (Thirty.pulse (3*r.val))=true :=
  by decide +kernel

private theorem partialClock (h : Ready x n) (r : Fin 4) :
    Distance x (n+56*r.val) (3*r.val) := by
  by_cases e : r.val=0
  · rw [e];rfl
  have g := h.seen
  rw [show 1506=36*r.val+(1506-36*r.val) by omega] at g
  have w : Window x n (56*r.val) (bits 16).testBit :=
    fun j hj => (windows h).1 _ (by omega)
  have t := Horizon.checked (by omega) w (Horizon.Seen.split g).1 (leading r)
  rw [Nat.add_zero,show 36*r.val=12*(3*r.val) by omega] at t
  exact (Thirty.seen _ _ _).mp t

private theorem flag : ∀r : Fin 4, probe 224 (bits 16) 1506 signal
    (12+36*r.val) (56*r.val+3) false=true := by decide +kernel

private theorem strobe (h : Ready x n) (r : Fin 4) :
    steps x (12+36*r.val) (n+(56*r.val+3))=false :=
  probe_ok (windows h).1 h.seen (flag r)

private theorem values : ∀r : Fin 4,
    let z := roll 224 (bits 16) signal (1308+36*r.val)
    ∀f : Fin 16, z.testBit (56*r.val+pin f)=f.val.testBit ((4-r.val)%4) :=
  by decide +kernel

private theorem taps (h : Ready x n) (r : Fin 4) (f : Fin 16) :
    steps x (1308+36*r.val) (n+(56*r.val+pin f))=f.val.testBit ((4-r.val)%4) := by
  have g := h.seen
  rw [show 1506=(1308+36*r.val)+(1506-(1308+36*r.val)) by omega] at g
  have w := rolled (by decide : 2≤224) (windows h).1 (Horizon.Seen.split g).1
  have d := inside f
  exact (w _ (show 56*r.val+pin f<224 by omega)).trans (values r f)

private theorem advance (h : Waiting x n i) (r : Fin 4) :
    Distance x (n+56*r.val) (i+3*r.val) := by
  have u : Distance x (n+56*r.val) i := by
    rw [show 56*r.val=14*(4*r.val) by omega]
    exact farther h.field h.pulses _
  have v := partialClock h.ready r
  rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from v,show trace _ _ _=_ from u,Nat.add_comm i,append_train]

private def phase (m : Nat) : Fin 4 := ⟨3*m%4,by omega⟩
private theorem identity (m : Nat) : (4-(phase m).val)%4=m%4 := by
  unfold phase
  simp only
  omega

theorem timing (h : Waiting x n (5*q)) (hm : m≤q) :
    steps x (1308+168*m) (n+(2019+168*m))=decide (m<q) := by
  let r := phase m
  let j := 9+3*m/4
  have e : 4*j+r.val=36+3*m := by unfold j r phase; simp only; omega
  have g := h.laps j
  rcases Nat.lt_or_eq_of_le hm with l|l
  · rw [decide_eq_true l]
    have v := advance g r
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le
      (show 109+14*m≤5*q+12*j+3*r.val by omega)
    rw [ha] at v
    have d : drop x (n+224*j+56*r.val)=stock := by
      rw [Rec.split,g.field,show 56*r.val=14*(4*r.val) by omega,shifted]
    rw [show 1308+168*m=12*(109+14*m) by omega,
        show n+(2019+168*m)=n+224*j+56*r.val+3 by omega]
    exact (congrFun (v.split.1.stock d wind) 3).trans (by decide +kernel : stock 3=true)
  · rw [decide_eq_false (show ¬m<q by omega)]
    have v := strobe g.ready r
    rw [←steps_add,show 12*(5*q+12*j)+(12+36*r.val)=1308+168*m by omega,
      show n+224*j+(56*r.val+3)=n+(2019+168*m) by omega] at v
    exact v

theorem output (h : Waiting x n (5*q)) (f : Fin 16) :
    steps x (1308+168*q) (n+(168*q+pin f))=f.val.testBit (q%4) := by
  have e : 4*(3*q/4)+(phase q).val=3*q := by unfold phase;simp only;omega
  have v := taps (h.laps (3*q/4)).ready (phase q) f
  rw [←steps_add,identity,
      show 12*(5*q+12*(3*q/4))+(1308+36*(phase q).val)=1308+168*q by omega,
      show n+224*(3*q/4)+(56*(phase q).val+pin f)=n+(168*q+pin f) by omega] at v
  exact v

theorem first (hn : 2≤n) (h : Running x n (5*q) false)
    (d : drop x n=entrance) (hm : m≤q) :
    Rule30.run (row x) (18576+168*m) (-10967-(n:Int))=decide (m<q) := by
  have g := timing (feed hn h d) hm
  rw [←steps_add,←run_eq] at g
  unfold atTime Cascade.frame at g
  rw [show 18576+168*m=17268+(1308+168*m) by omega,
      show -10967-(n:Int)=0+↑(17268+(1308+168*m):Nat)-
        ↑(n+27524+(2019+168*m):Nat) by omega]
  exact g

theorem read (hn : 2≤n) (h : Running x n (5*q) false)
    (d : drop x n=entrance) (f : Fin 16) :
    Rule30.run (row x) (18576+168*q) (-8948-(n:Int)-↑(pin f))=f.val.testBit (q%4) := by
  have g := output (feed hn h d) f
  rw [←steps_add,←run_eq] at g
  unfold atTime Cascade.frame at g
  rw [show 18576+168*q=17268+(1308+168*q) by omega,
      show -8948-(n:Int)-↑(pin f)=0+↑(17268+(1308+168*q):Nat)-
        ↑(n+27524+(168*q+pin f):Nat) by omega]
  exact g

end Field.Pair.Prime.Rotor.Table
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
