import Rule30.MovingReelDuoResult

/-!
A one-tick complement on the right-moving characteristic generates
each later selector read. The same visits occur on the legal high
branch and after forcing only the earlier terminal high.
-/
namespace Rule30.MovingReel.Duo
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit same)
open Rotor.Front.Pair.Compass.Growth (replace)
open Select (spin)

def pin (m j t : Nat) := Dual.right (slotAt j m)+↑t
def onRay (m j : Nat) (z : Row) (t : Nat) := run z t (pin m j t)

theorem window (j n : Nat) : Dual.clock (j+1)+9≤when j n := by
  have a := Dual.order (room n j)
  unfold when Dual.change
  omega

theorem aligned {m n : Nat} (l : n≤m) (j : Nat) : when j n≤when j m := by
  have g := Dual.order (show slotAt j n≤slotAt j m by unfold slotAt;omega)
  unfold when Dual.change
  omega

theorem offset (m j n : Nat) (d : Nat) (l : d=9 ∨ d=8) :
    onRay m j (Dual.lower (slotAt j m)) (when j n-d)=
      (if d=9 then !spin false n else spin false n) := by
  rw [onRay,pin,Dual.literal,periodic,ether]
  have w := window j n
  have a := code j m
  have b := code j n
  let x : Int := if spin false m then 110 else 0
  let y : Int := if spin false n then 110 else 0
  have q : Dual.right (slotAt j m)=13-↑(when j m) := rfl
  have h : ((when j m:Int)%143)=x := a
  have g : ((when j n:Int)%143)=y := b
  rw [q,same (j:=25-x+40*(y-↑d)) (by omega),
    same (i:=12+(13-↑(when j m))) (j:=25-x) (by omega)]
  unfold x y
  rcases l with rfl|rfl <;> cases spin false m <;> cases spin false n <;> decide +kernel

variable {m j k n : Nat} {b : Bool}

theorem gate (a : chosen m j b=true) (l : n≤m) :
    onRay m j (seed m j b) (when j n-9)=(!spin false n) ∧
    onRay m j (seed m j b) (when j n-8)=spin false n ∧
    onRay m j (seed m j b) (when j n)=spin false n := by
  have h := (terminalRead m j b).1.symm.trans a
  have r (d : Nat) (p : d=9 ∨ d=8) :
      onRay m j (seed m j b) (when j n-d)=
        (if d=9 then !spin false n else spin false n) := by
    have f := aligned l j
    have q : when j n-d≤Dual.change (slotAt j m) := Nat.le_trans (Nat.sub_le _ _) f
    rw [←offset m j n d p,onRay,onRay,seed,
      Dual.below (active h) q (by unfold pin Dual.right;omega)]
  exact ⟨r 9 (.inl rfl),r 8 (.inr rfl),carries h l⟩

theorem follows {t : Nat} (a : chosen m j b=true)
    (u : Dual.clock (j+1)≤t) (e : t≤when j m) :
    let z := Dual.press (j+1) true (seed m j (!b))
    run z (t-Dual.clock (j+1)) (pin m j t)=onRay m j (seed m j b) t := by
  have h := (terminalRead m j b).1.symm.trans a
  have r : pin m j t≤17 := by unfold pin Dual.right;unfold when at e;omega
  dsimp only
  rw [onRay,seed,seed,Dual.protectedX (by rw [Nat.add_sub_of_le u];exact e) r,
    Nat.add_sub_of_le u,Dual.below (active h) e r]

/-- This diagnostic follows the ray, without asserting that a
disturbed western guard still protects the detector. -/
theorem carriesEdit (a : chosen m j b=true) (l : k≤n) (g : n≤m) :
    let t := when j k-9
    let v := pin m j t
    let z := run (seed m j b) t
    onRay m j (seed m j b) (when j n)=spin false n ∧
    run (replace z v (!(z v))) (when j n-t) (whereAt m j n)≠spin false n := by
  let t := when j k-9
  let v := pin m j t
  let z := run (seed m j b) t
  have r : Rightmost (replace z v (!(z v))) z v :=
    ⟨by simp [replace],fun i h=>if_neg (by omega)⟩
  have w : t≤when j n := Nat.le_trans (Nat.sub_le _ _) (aligned l _)
  have p := (r.after (when j n-t)).1
  have f : v+↑(when j n-t:Nat)=whereAt m j n := by unfold v pin whereAt;omega
  unfold z at p
  rw [f,←run_add,Nat.add_sub_of_le w] at p
  have q := (gate a g).2.2
  exact ⟨q,fun u=>p (u.trans q.symm)⟩

end Rule30.MovingReel.Duo
