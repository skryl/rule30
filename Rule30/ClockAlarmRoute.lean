import Rule30.ClockAlarmDistance

/-!
A single fixed observation begins on row zero, before the computation
produces a token. The early observations lie inside the synchronized
region. After the token arrives, it passes through identity packets.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open ClockSelector.Background (sky)

def count (n : Nat) := n/12+1
def seam (j : Int) (n : Nat) := j-456*↑(count n)
def deadline (n : Nat) := n+312*count n
def place (j : Int) (n : Nat) := seam j n+↑(deadline n)

variable {x : Row} {j : Int} {n t : Nat} {b : Bool}

theorem train_early (h : Train (frame x n) j b) (align : j%456=0)
    (clock : n%12=0) (ht : t<n) :
    Port (frame x t) (seam j n) = Port (sky t) (seam j n) ∧
    Safe (frame x t) (seam j n) (seam j n+↑(deadline n-t)) := by
  have tail := h.lower align
  rw [←period 0 n clock,Nat.zero_add] at tail
  have rest := shadow (x:=frame x t) (p:=t) (u:=n-t) align (by omega)
    (by rw [← Ruler.add,show t+(n-t)=n by omega]; exact tail)
  have s := limit (n-t)
  have a : seam j n+↑(deadline n-t)<j-↑(distance (n-t)) := by
    unfold seam deadline count
    omega
  have d : 7≤deadline n-t := by unfold deadline count; omega
  constructor
  · rw [Port,Port,rest _ (by omega),rest _ (by omega)]
  exact safe (by omega) (not_hit rest a)

theorem route (h : Train (frame x n) j b) (align : j%456=0) (clock : n%12=0) :
    Before x (seam j n) (deadline n) ∧
    frame x (deadline n) (seam j n) = b := by
  obtain ⟨q,r⟩ := h.carry align (count n) (by unfold count; omega)
  constructor
  · intro t lt
    by_cases early : t<n
    · exact train_early h align clock early
    unfold deadline at lt
    have g := q (t-n) (by omega)
    rw [←Ruler.add,show n+(t-n)=t by omega,
        show 312*count n-(t-n)=deadline n-t by unfold deadline; omega] at g
    have e : sky (t-n)=sky t := by
      rw [←period (t-n) n clock,show t-n+n=t by omega]
    rw [e] at g
    exact g
  rw [deadline,Ruler.add]
  exact r

end Rule30.ClockAlarm
