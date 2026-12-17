import Rule30.PentaTollSwiftWakeThirdToggle

/-!
Every 4 to 3 transition in the settled cycle can be used for
the isolated comparison. Omitting that one physical borrow
changes the first stationary report by exactly twenty ticks.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2200000

def cycle (e : Bool) (k : Nat) := 8*k+4*(!e).toNat
def send (x : Row) (k : Nat) := beat (cycle (mode x) k)-4

variable {x : Row} {b c : Bool} {n s : Nat}

theorem selected (x : Row) (k : Nat) : Borrow x (send x k) := by
  unfold Borrow send cycle beat channel
  cases mode x
  · simp only [Bool.not_false,Bool.toNat_true,ZeroReturn.lane]
    rw [show (16847006+5*(8*k+4*1)-4+7)%40=29 by omega]
    exact ⟨by omega,by omega,by decide⟩
  simp only [Bool.not_true,Bool.toNat_false,ZeroReturn.lane]
  rw [show (16847006+5*(8*k+4*0)-4+7)%40=9 by omega]
  exact ⟨by omega,by omega,by decide⟩

theorem Settled.before (g : Settled x) (k : Nat) :
    let t := send x k+4
    reg (ray x) t=4 ∧ reg (ray x) (t+5)=3 ∧
    ray x (send x k) 842461=true ∧ Turn (ray x) t := by
  let m := cycle (mode x) k
  have a := g.aligned.turn m (by unfold beat;omega)
  have p := g.aligned.state m (by unfold beat;omega)
  have b := size (ray x) (beat m)
  have u : reg (ray x) (beat m)=4 := by
    have q : m=8*k+4*(!(mode x)).toNat := rfl
    cases hd : mode x <;> simp [hd,Bool.toNat] at p q <;> omega
  have r := a.2.2.1
  rw [u] at r
  dsimp only
  rw [show send x k+4=beat m by unfold send m beat;omega]
  exact ⟨u,r,((selected x k).shape g).1,a⟩

theorem shift (a : Initial x b c) (q : Borrow (beginAt x b c) s) (v : s+28≤deadline n) :
    let z := beginAt x b c
    let old := hit n (value b c (mode z))
    let now := hit n (value b c (!mode z))
    let y := present n x b c (trial z s)
    First (run (board x n)) old ∧ First y now ∧ ¬signal (y old) ∧
      ((mode z=false ∧ now=old+20) ∨ (mode z=true ∧ old=now+20)) := by
  let z := beginAt x b c
  have w : West z (trial z s) := fun t i h => west _ _ _ _ (by omega)
  have g := q.aligned a.transmitted
  have h := (answer b c (mode z)).1
  have r : hit n (value b c (mode z))≤hit n 7 := by unfold hit;omega
  refine ⟨a.alarm n,first w a g v,?_,?_⟩
  · rw [unique w a g v r]
    cases mode z <;> simp [hit,value,Bool.toNat] <;> omega
  cases mode z <;> simp [hit,value,Bool.toNat] <;> omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
