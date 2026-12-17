import Rule30.PentaTollSwiftWakeRingEffect
import Rule30.PentaTollSwiftWakeRingRun

/-!
Translate the source experiment to the actual row. From any settled
digit at any later date, changing just that site affects the next
XOR repeatedly. On every stationary adjacent pair the two rows
must also differ repeatedly. The latter assertion is about raw
inputs and does not require the combined alarm to change.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x y : Row} {c : ZeroReturn.State} {a b : Bool}

def positioned (n s : Nat) (j : Int) := ↑(distance n)+j-↑(10+s:Nat)

theorem current (n s : Nat) (a b : Bool) (j : Int) :
    ray (run (install n a b) (10+s)) 0 (positioned n s j)=ray (stage a b false) s j := by
  rw [origin,readRun n,positioned]

theorem offset (n s : Nat) (a b : Bool) (j : Int) (u : Nat) :
    ray (run (install n a b) (10+s)) u (positioned n s j)=
    ray (stage a b false) (s+u) j := by
  rw [readRun n,ray,←run_add,positioned,←Nat.add_assoc,
    show (↑(distance n):Int)+j-↑(10+s:Nat)-↑u=↑(distance n)+j-↑(10+s+u:Nat) by omega]

theorem offsetInverted (n s : Nat) (a b : Bool) (k j : Int) (u : Nat) :
    ray (invert (run (install n a b) (10+s)) (positioned n s k)) u (positioned n s j)=
    ray (invert (ray (stage a b false) s) k) u j := by
  let d : Int := ↑(distance n)-↑(10+s:Nat)
  have e : invert (run (install n a b) (10+s)) (positioned n s k)=
      move (invert (ray (stage a b false) s) k) d := by
    funext i
    have g := current n s a b (i-d)
    rw [origin,show positioned n s (i-d)=i by unfold positioned d;omega] at g
    simp only [invert,move,g,show (i=positioned n s k)=(i-d=k) by
      apply propext;unfold positioned d;omega]
  rw [e,ray,shift,show positioned n s j-↑u-d=j-↑u by unfold positioned d;omega]
  rfl

theorem differing {q : Int} (v : ∀ t,ray y t q=(!ray x t q)) (station : Int)
    (t : Nat) (l : q-↑t<station) :
    ∃ u,t≤u ∧ u≤t+(station-1-(q-↑t)).toNat ∧
      (run y u station≠run x u station ∨ run y u (station-1)≠run x u (station-1)) := by
  apply Classical.byContradiction
  intro no
  have h (d : Nat) (p : d≤(station-1-(q-↑t)).toNat) :
      run (run y t) d station=run (run x t) d station ∧
      run (run y t) d (station-1)=run (run x t) d (station-1) := by
    rw [←run_add,←run_add]
    exact ⟨Classical.byContradiction (fun bad => no ⟨t+d,by omega,by omega,.inl bad⟩),
      Classical.byContradiction (fun bad => no ⟨t+d,by omega,by omega,.inr bad⟩)⟩
  have g := Center.recover h
  rw [show station-1-↑(station-1-(q-↑t)).toNat=q-↑t by omega] at g
  change ray y t q=ray x t q at g
  rw [v] at g
  simp at g

theorem Bank.physical (r : Bank (stage a b false) c) (n s i : Nat)
    (h : (r.cell i).tick≤s) :
    let q := positioned n s (r.cell i).site
    let j := positioned n s ((r.cell i).next (stage a b false)).site
    let x := run (install n a b) (10+s)
    let y := invert x q
    (∀ t,ray y t q=(!ray x t q)) ∧
    (∀ t,delay (r.cell i)≤t → ∃ u,t≤u ∧ u≤t+(r.cell i).len ∧
      Operates x u j ∧ Operates y u j ∧ ray y u (j-2)=(!ray x u (j-2)) ∧
      ((ray y u j=ray x u j) ↔ (ray y (u+1) j≠ray x (u+1) j))) := by
  let k := ((r.cell i).next (stage a b false)).site
  constructor
  · intro t
    rw [offsetInverted,offset]
    exact r.opposite i s h (Ring.isolated _ _ _) t
  intro t l
  obtain ⟨u,d,v,g⟩ := r.isolated i h t l
  have z : s+(u+1)=s+u+1 := by omega
  refine ⟨u,d,v,?_⟩
  have e : positioned n s k-2=positioned n s (k-2) := by unfold positioned;omega
  have w : positioned n s k-1=positioned n s (k-1) := by unfold positioned;omega
  unfold k at e w
  simp only [Operates,e,w,offsetInverted,offset,z]
  exact g

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
