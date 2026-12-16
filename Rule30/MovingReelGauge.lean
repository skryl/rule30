import Rule30.MovingReelSandContact
import Rule30.Packet

/-!
An active-low check of the stored bit. The same western pulse
meets either the undisturbed medium or the generated marker.
-/
namespace Rule30.MovingReel.Gauge
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit first)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (wall)
open Packet (Has evolve)

def lead (j : Int) :=
  if -106≤j ∧ j≤ -2 then (0x15fd50eb7794178e267ebce75a9:Nat).testBit (j+106).toNat
    else bit (246-39*7+j)
def pulse (j : Int) :=
  if -50≤j ∧ j≤5 then (0x99017b8287394a:Nat).testBit (j+50).toNat else wall j
def window (j : Int) := if j<6 then pulse j else (42:Nat).testBit (j-6).toNat

def strip := 0xde5d7f543adde505e3899faf39d6a7e71
def signal := 0x16b79694c80bdc143
def warm := 0x2a99017b8287394ae0e6
def sample (v : Nat) (s : Int) (t : Nat) : Row := fun j=>
  (evolve v t).testBit (j+s-↑t).toNat

theorem packedLead : Has lead (-120) 133 strip := by
  exact fun i l=>(by decide +kernel : ∀j : Fin 133,strip.testBit j.val=lead (-120+↑j.val)) ⟨i,l⟩

theorem packedSignal : Has pulse (-33) 66 signal := by
  exact fun i l=>(by decide +kernel : ∀j : Fin 66,signal.testBit j.val=pulse (-33+↑j.val)) ⟨i,l⟩

theorem packedWarm : Has window (-66) 80 warm := by
  exact fun i l=>(by decide +kernel : ∀j : Fin 80,warm.testBit j.val=window (-66+↑j.val)) ⟨i,l⟩

variable {x : Row} {b j : Int} {n v t : Nat}

theorem cell (h : Has x (-b) n v) (l : -b+↑t≤j) (r : j+↑t< -b+↑n) :
    run x t j=sample v b t j := by
  have q := h.after t (m:=n-2*t) (by omega) (j+b-↑t).toNat (by omega)
  rw [show -b+↑t+↑(j+b-↑t).toNat=j by omega] at q
  exact q.symm

theorem seen (h : Has x (-b) n v) (l : -b+↑t≤ -2) (r : 1+↑t< -b+↑n) :
    lit (run x t) ↔ lit (sample v b t) := by
  rw [lit,lit,cell h (by omega) (by omega),cell h (by omega) (by omega),
    cell h (by omega) (by omega),cell h (by omega) (by omega)]

theorem dark {t : Nat} (l : t<7) : ¬lit (run lead t) := by
  rw [seen (b:=120) packedLead (by omega) (by omega)]
  exact (by unfold lit;decide +kernel : ∀k : Fin 7,¬lit (sample strip 120 k.val)) ⟨t,l⟩

theorem hot : first pulse 31 := by
  constructor
  · rw [seen (b:=33) packedSignal (by decide) (by decide)];unfold lit;decide +kernel
  intro t l
  rw [seen (b:=33) packedSignal (by omega) (by omega)]
  exact (by unfold lit;decide +kernel : ∀k : Fin 31,¬lit (sample signal 33 k.val)) ⟨t,l⟩

theorem arrived : run lead 7=pulse := by
  funext j
  by_cases h : -113≤j ∧ j≤5
  · rw [cell (b:=120) packedLead (by omega) (by omega)]
    have e : ∀i : Fin 119,sample strip 120 7 (-113+↑i.val)=pulse (-113+↑i.val) := by decide +kernel
    have f := e ⟨(j+113).toNat,by omega⟩
    dsimp only at f
    rwa [show (-113:Int)+↑(j+113).toNat=j by omega] at f
  let ether : Row := fun i=>bit (246-39*7+i)
  have e : run lead 7 j=run ether 7 j := by
    apply light_cone
    intro i l r
    rw [lead,if_neg (by omega)]
  have shifted (n : Nat) (i : Int) : run ether n i=bit (246-39*7+i+39*↑n) := by
    induction n generalizing i with
    | zero => simp [run,ether]
    | succ n ih =>
      rw [run,step,ih,ih,ih,show 246-39*7+(i-1)+39*↑n=246-39*7+i+39*↑n-1 by omega,
        show 246-39*7+(i+1)+39*↑n=246-39*7+i+39*↑n+1 by omega,
        Rotor.Front.Pair.Compass.Queue.Flare.tick]
      congr 1;omega
  rw [e,shifted,pulse,if_neg (by omega),wall]
  congr 1;omega

end Rule30.MovingReel.Gauge
