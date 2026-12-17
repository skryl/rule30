import Rule30.PentaTollSwiftWakeSwitchRelay
import Rule30.PentaTollSwiftWakeWestGate

/-!
One finite encoding per literal word, with exactly one varying
physical cell for the initial carry. Both settings have the same
western program and the same periodic left tail. The western word
can depend on the input digits. After the finite loading phase the
western half returns every turn, while site 5 changes every turn.
This forces an unlimited ladder of moving digits on the same rows.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
open Rule30.Two.Feedback
open Rotor.Front.Pair.Compass.Pulse (dark)
open Transit.Front (Rays)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def machine (w : List Bool) :=
  Toll.code (program w) (finish w) 1 (latch false) (fun input => latch (input.headD false))

theorem installed (c : Bool) (w : List Bool) :
    (machine w).row [c]=row c w := by
  have h := (periodic w (finish w) (by omega)).built (runs false w)
    (fun input => latch (input.headD false)) [c]
  rw [placed] at h
  exact h

theorem bound (c : Bool) (w : List Bool) :
    ((machine w).data [c]).length+(machine w).left.bits.length≤
      69537*(finish w+1)+8+2^(139074*(finish w+1)) :=
  Toll.budget _ _ _ _ _ _

theorem alarmAt (c : Bool) (w : List Bool) (t : Nat) :
    Toll.plate.fires (run ((machine w).row [c]) t) ↔
      c=true ∧ Open w 0 ∧ ∃ m,t=date w+139074*m := by
  rw [installed,schedule (seeded _ _),high,overflow,Open]
  constructor
  · rintro ⟨⟨a,b⟩,g⟩
    exact ⟨a,fun i _ => b i,g⟩
  rintro ⟨a,b,g⟩
  exact ⟨⟨a,fun i => b i (by omega)⟩,g⟩

theorem sameProgram (w : List Bool) :
    (machine w).row [true]=flip7 ((machine w).row [false]) := by
  rw [installed,installed]
  exact literal false w

variable {x : Row} {c : Bool} {w : List Bool}

theorem west (h : Ready x c w) (k : Nat) (l : finish w≤k) :
    West (run x (69537*k)) := by
  intro i u
  have e := (turn h (k+1)).base i u
  rw [Nat.mul_succ,run_add,(periodic w k l).same] at e
  exact e.trans ((turn h k).base i u).symm

theorem motion (h : Ready x c w) (k : Nat) (l : finish w≤k) :
    Change x k := by
  have u := turn h k
  have v := turn h (k+1)
  rw [active _ _ _ l] at u
  rw [active _ _ _ (by omega),toggle _ _ l,Nat.mul_succ] at v
  rw [Change,(burstCells u).1,(burstCells v).1]
  simp

private theorem noReturn (h : Ready x c w) {j : Nat} (l : 0<j) :
    Ruler.frame x (69537*j)≠x := by
  intro e
  let d := 69537*j
  have shift (t : Nat) : run x (d+t) 5=run x t (5-↑d) := by
    have f := congrFun (Ruler.add x d t) (5-↑d-↑t)
    change Ruler.frame x d=x at e
    rw [e,Ruler.frame,Ruler.frame,show (5:Int)-↑d-↑t+↑(d+t:Nat)=5 by omega,
      Int.sub_add_cancel] at f
    exact f
  let k := finish w
  apply motion h (k+j) (by unfold k;omega)
  rw [show 69537*(k+j)=d+69537*k by unfold d;omega,Nat.add_assoc,shift,shift,run_add]
  exact west h k (by omega) _ (by unfold d;omega)

theorem digits (c : Bool) (w : List Bool) :
    ∃ r, Rays (row c w) 1 r ∧ Rays (row c w) 69537 r := by
  have z : Clear (row c w) 7 := by
    intro i l
    rw [row,Toll.row,if_neg (by omega),if_neg (by omega)]
  have pick (i : Nat) : ∃ j,Rightmost (Ruler.frame (row c w) (69537*2^i)) (row c w) j := by
    apply exists_rightmost (noReturn (seeded c w) (Nat.two_pow_pos i)) (r:=7)
    exact fun j l => ((dark z _).2 j l).trans (z j l).symm
  let r (i : Nat) := Classical.choose (pick i)
  have h : Rays (row c w) 69537 r := fun i => Classical.choose_spec (pick i)
  exact ⟨r,unit h z,h⟩

theorem branches (c : Bool) (w : List Bool) :
    let x := (machine w).row [c]
    ∃ r, Rays x 1 r ∧ ∀ i,∃ a : Bool,∀ y : Bool,∀ n L : Nat,∀ z : Arithmetic.Tape,
      ∃ u,L≤u ∧ West.Branch x (r (i+1)) u a y ∧
        ∀ k,k<n → Ruler.frame x u (r (i+4+k))=z k := by
  rw [installed]
  obtain ⟨r,h,_⟩ := digits c w
  exact ⟨r,h,West.branch h⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
