import Rule30.WatchHeadCanalSoloLockPhase

/-! A 54-bit cone suffices to follow the earliest discrepancy
through the gate's first five rows and every east-going phase.
Every more distant eastern bit can be arbitrary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5500

open Plan.Packed (join)

def whereAt (s : Int) (t k : Nat) := (↑k-22-s-24*↑t)%137
def reference (s : Int) (t i : Nat) := Steer.base (↑i-22-s-24*↑t)

abbrev Cert (s : Int) (data t k : Nat) :=
  k+1+2*t≤54 ∧
  (∀i : Fin k,(Packet.evolve data t).testBit i.val=reference s t i.val) ∧
  (Packet.evolve data t).testBit k≠reference s t k

variable {x : Row} {j : Int}

theorem atTick {p b t k : Nat} {s : Int}
    (w : ∀i<j,x i=Steer.wall (j+s) i) (a : Has x j 32 b)
    (pre : ∀i : Fin 22,p.testBit i.val=Steer.base (↑i.val-22-s))
    (small : t≤11) (r : Cert s (join 1 22 p b) t k) :
    Departure (run x t) (j-22+↑t+↑k) (j+s+25*↑t) := by
  have h : Has x (j-22) 22 p := by
    intro i hi
    rw [w _ (by omega),Steer.wall,show j-22+↑i-(j+s)=↑i-22-s by omega]
    exact pre ⟨i,hi⟩
  rw [show j=(j-22)+↑(22:Nat) by omega] at a
  have f := (h.append a).after (m:=k+1) t r.1
  have z (i : Nat) : Steer.wall (j+s+25*↑t) (j-22+↑t+↑i)=reference s t i := by
    rw [Steer.wall,show j-22+↑t+↑i-(j+s+25*↑t)=↑i-22-s-24*↑t by omega];rfl
  constructor
  · intro i hi
    by_cases c : i<j-22+↑t
    · have p := r.1
      rw [←Steer.run_wall]
      exact light_cone (fun l _ _ => w _ (by omega))
    let n := (i-(j-22+↑t)).toNat
    have l : n<k := by unfold n;omega
    rw [show i=j-22+↑t+↑n by unfold n;omega,←f n (by omega),z]
    exact r.2.1 ⟨n,l⟩
  rw [←f k (by omega),z]
  exact r.2.2

def startup (t : Nat) := [22,22,20,18,18][t]?.getD 0
def outgoing (t : Nat) := [22,20,20,18,18,16,14,17,16,14,14][t]?.getD 0

set_option maxHeartbeats 2200000

theorem onset {b : Bool} (h : Gate.Ready x j b) {t : Nat} (l : t<5) :
    Departure (run x t) (j-32-22+↑t+↑(startup t)) (j-32+148+25*↑t) := by
  have q : ∀r : Fin 5,Cert 148 (join 1 22 0x2731d9 Gate.pad) r.val (startup r.val) := by
    decide +kernel
  have w (i : Int) (p : i<j-32) : x i=Steer.wall (j-32+148) i := by
    rw [show j-32+148=j+116 by omega,h.lower i p]
  exact atTick w h.patch (by decide +kernel) (by omega) (q ⟨t,l⟩)

theorem lane (h : Present x j true) {t : Nat} (l : t<11) :
    Departure (run x t) (j-22+↑t+↑(outgoing t)) (j+0+25*↑t) := by
  have q : ∀r : Fin 11,Cert 0 (join 1 22 0xc2ce6 (Steer.body true)) r.val (outgoing r.val) := by
    decide +kernel
  have w (i : Int) (p : i<j) : x i=Steer.wall (j+0) i := by rw [Int.add_zero,h.below i p]
  exact atTick w h.window (by decide +kernel) (by omega) (q ⟨t,l⟩)

theorem boot {b : Bool} (h : Gate.Ready x j b) {t : Nat} (l : t<5) :
    AtPhase (run x t) (whereAt 148 t (startup t)) :=
  ⟨_,_,onset h l,by unfold whereAt;congr 1;omega⟩

theorem passing (h : Present x j true) {t : Nat} (l : t<11) :
    AtPhase (run x t) (whereAt 0 t (outgoing t)) :=
  ⟨_,_,lane h l,by unfold whereAt;congr 1;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
