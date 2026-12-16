import Rule30.PentaTollSwiftBootAttach

/-! Finite certificates for a repeated copy. The same program is
used on every cycle, including the ones beyond the tested horizon.
For successful pairs a path to each later output must cross the
unprotected east at every intervening reset. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
open EyeLatch (Trail)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def rig := Attach.rig (supply cards menu 0) 834444

theorem restored : Attach.Restored (supply cards menu 0) 834444 := by
  refine ⟨by decide,?_⟩
  intro i l
  have e := captured false []
  have t := (live e 6).base i l
  have k : supply cards menu 6=supply cards menu 0 := periodic 0 1
  rw [k] at t
  exact t.trans (e.base i l).symm

theorem installed (b : Bool) (w : List Bool) : rig.row (b::w)=row b w :=
  restored.installed b w

theorem start (b : Bool) (w : List Bool) : seen (row b w) 0=b := read b w

def Copies (w : List Bool) (k : Nat) :=
  ∀b j,j≤k → run (trial k b w) (834444*j) 220=b

theorem copy_iff (w : List Bool) (k : Nat) :
    Copies w k ↔ ∀b j,j≤k → seen (rig.row (b::w)) j=b := by
  unfold Copies
  constructor <;> intro h b j l
  · rw [installed,finite k _ _ j l,h b j l]
  simpa only [installed,finite k _ _ j l] using h b j l

theorem tapped (b : Bool) (w : List Bool) (n : Nat) :
    let x := rig.row (b::w)
    run x (349+834444*n) (-1)=seen x n := by
  rw [installed]
  have g := (functioning (captured b w) n).1
  rw [lights] at g
  have e := (List.cons.inj g).1
  rw [←run_add,show 344+834444*n+5=349+834444*n by omega] at e
  exact e

theorem loop {w : List Bool} {k : Nat} (h : Copies w k) (b : Bool) (j : Nat) (l : j<k) :
    let x := rig.row (b::w)
    run x (834444*(j+1)) 220=run x (349+834444*j) (-1) ∧
    run x (417566+834444*j) 4=false := by
  have a := (copy_iff w k).mp h b
  refine ⟨(a (j+1) l).trans ((tapped b w j).trans (a j (by omega))).symm,?_⟩
  have d := ((functioning (captured b w) j).2 0 (by decide)).2
  simpa only [installed,Nat.mul_zero,Nat.add_zero] using d

theorem crosses (w : List Bool) (k i : Nat) (l : i<k)
    (d : seen (row false w) k≠seen (row true w) k) :
    let x := row false w
    let y := row true w
    let s := 417566+834444*i
    let t := 834444*k-s
    ∃z : Int,8≤z ∧ z≤220+↑t ∧ Trail x y 220 s z ∧ Trail (run x s) (run y s) z t 220 := by
  let s := 417566+834444*i
  let t := 834444*k-s
  rw [seen,seen,show 834444*k=s+t by unfold s t;omega,run_add _ s t,run_add _ s t] at d
  obtain ⟨z,u,a⟩ := EyeLatch.follows d
  obtain ⟨j,g,r⟩ := EyeLatch.follows u
  obtain rfl := (isolated w j).mp g
  have e : ¬z<8 := fun f=>u (same (captured false w) (captured true w) i i _ f)
  have := EyeLatch.bounds a
  exact ⟨z,by omega,by omega,r,a⟩

theorem transport {w : List Bool} {k : Nat} (h : Copies w k) (i : Nat) (l : i<k) :
    let x := rig.row (false::w)
    let y := rig.row (true::w)
    let s := 417566+834444*i
    let t := 834444*k-s
    ∃z : Int,8≤z ∧ z≤220+↑t ∧ Trail x y 220 s z ∧ Trail (run x s) (run y s) z t 220 := by
  rw [installed,installed]
  apply crosses w k i l
  rw [finite k _ _ k (Nat.le_refl k),finite k _ _ k (Nat.le_refl k),
    h false k (Nat.le_refl k),h true k (Nat.le_refl k)]
  decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
