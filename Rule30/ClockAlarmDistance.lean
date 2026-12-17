import Rule30.ClockAlarmRun

/-!
The inverse preparation need not reserve an entire packet per tick.
One 456-cell packet contains a sequence of 48 synchronizing words,
read from high to low. At each cut, the observed output fixes the
two predecessor bits independently of the unknown higher cells.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open Quad.Glider.Courier (Below)
open ClockSelector.Background (tile sky recover)
open HiddenTile (Strip)

set_option exponentiation.threshold 1024
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def cut (i : Nat) := [0,7,22,29,34,49,57,65,74,81,86,98,103,112,118,125,130,
  145,153,167,182,189,194,206,211,220,226,233,238,253,261,275,284,291,296,308,
  313,322,328,335,340,355,363,377,386,393,398,404,456][i]?.getD 456

def distance (u : Nat) := 456*(u/48)+cut (u%48)
def chunk (i : Nat) := tile (48-i) >>> (456-cut (i+1))

theorem small : ∀ i : Fin 48,
    cut i < cut (i.val+1) ∧ cut (i.val+1) ≤ 456 ∧ cut i ≤ 10*i.val+2 := by
  decide +kernel

theorem fixed : ∀ i : Fin 48, ∀ a b : Bool,
    recover (chunk i) (cut (i.val+1)-cut i) a b =
    recover (chunk i) (cut (i.val+1)-cut i) false false := by
  decide +kernel

theorem limit (u : Nat) : distance u ≤ 10*u+2 := by
  have g := (small ⟨u%48,by omega⟩).2.2
  unfold distance
  dsimp only at g
  omega

theorem succ (u : Nat) : distance (u+1)=456*(u/48)+cut (u%48+1) := by
  unfold distance
  by_cases h : u%48=47
  · rw [h,show (u+1)%48=0 by omega,show (u+1)/48=u/48+1 by omega,
      show cut 0=0 by rfl,show cut (47+1)=456 by rfl]
    omega
  rw [show (u+1)%48=u%48+1 by omega,show (u+1)/48=u/48 by omega]

variable {x : Row} {j : Int} {p u : Nat}

theorem earlier (align : j%456=0) (clock : (p+(u+1))%12=0)
    (h : Below (frame x 1) (sky (p+1)) (j-distance u)) :
    Below x (sky p) (j-distance (u+1)) := by
  let i : Fin 48 := ⟨u%48,by omega⟩
  let r := j-↑(distance (u+1))
  let d := cut (i.val+1)-cut i
  have a := small i
  have b : r+↑d = j-↑(distance u) := by
    unfold d r
    rw [succ]
    change _ = j-↑(456*(u/48)+cut i)
    change j-↑(456*(u/48)+cut (i.val+1))+_ = _
    omega
  have strip : Strip (sky (p+1)) r d (chunk i) := by
    intro k hk
    have modEq : (p+1)%12=(48-i.val)%12 := by dsimp only [i]; omega
    have site : ((r+↑k)%456).toNat=k+(456-cut (i.val+1)) := by
      unfold d at hk
      unfold r
      rw [succ]
      change ((j-↑(456*(u/48)+cut (i.val+1))+↑k)%456).toNat=_
      omega
    rw [sky,chunk,Nat.testBit_shiftRight,site,tile,modEq]
    rw [Nat.add_comm k]
    rfl
  have s : Strip (frame x 1) r d (chunk i) := by
    intro k hk
    rw [h _ (by omega)]
    exact strip k hk
  have f : Strip (frame (sky p) 1) r d (chunk i) := by
    rw [ClockSelector.Background.forward]; exact strip
  have eq : (x r,x (r+1)) = (sky p r,sky p (r+1)) := by
    rw [ClockSelector.Background.scan s, ClockSelector.Background.scan f]
    exact (fixed i _ _).trans (fixed i _ _).symm
  have low : Below (frame x 1) (frame (sky p) 1) r := by
    rw [ClockSelector.Background.forward]
    exact fun k hk => h k (by omega)
  exact low.back (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem shadow (align : j%456=0) (clock : (p+u)%12=0)
    (h : Below (frame x u) (sky (p+u)) j) :
    Below x (sky p) (j-distance u) := by
  induction u generalizing x p with
  | zero =>
    rw [Ruler.origin] at h
    rw [show distance 0=0 by rfl,Int.natCast_zero,Int.sub_zero]
    exact h
  | succ u ih =>
    rw [Nat.add_comm u 1,Ruler.add,show p+(1+u)=p+1+u by omega] at h
    exact earlier align clock (ih (p:=p+1) (by omega) h)

end Rule30.ClockAlarm
