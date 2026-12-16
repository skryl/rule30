import Rule30.MovingReelBeadSignal

/-!
At every reached source selector command the control is written
one site to the left and carried into the next read. We certify
every intervening tick for all eastern completions.
-/
namespace Rule30.MovingReel.Bead
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (stops)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates hiding stops input wire
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Rotor.Front.Pair.Compass.Growth (replace)

def age (n d : Nat) := clock n+1+d
def point (j n d : Nat) := Field.track (j+1) (age n d)

theorem positions (j n : Nat) :
    point j n 0=arm j n-1 ∧ age n 25=clock (n+1) ∧ point j n 25=arm j (n+1) := by
  unfold point Field.track age arm wire clock
  omega

theorem spinMore (b : Bool) (n k : Nat) : spin (spin b n) k=spin b (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin,ih,Nat.add_succ,spin]

variable {i j n d : Nat} {b : Bool} {s : Row}

theorem cutAt (a : n≤i) (g : n≤j) (l : d≤25)
    (p : ∀k<point j n d,s k=run (seed i j b) (age n d) k) :
    (detector.eventually s ↔ j≤i ∧ spin (s (point j n d)) (j-n)=false) ∧
    (detector.eventually s →
      detector.fires (run s (due j-age n d)) ∧
      ∀k<due j-age n d,¬detector.fires (run s k)) := by
  have z := Field.gap (x:=i+1) (y:=j+1) (n:=n) (d:=d) (b:=!b)
    (t:=age n d) (by omega) (by omega) l rfl (s:=s) p
  rw [Nat.succ_le_succ_iff,show j+1-n-1=j-n by omega,←issue] at z
  exact z

theorem later {t : Nat} (h : t≤due j) :
    detector.eventually (run (seed i j b) t) ↔ stops (input i j b) := by
  constructor
  · rintro ⟨m,e⟩
    exact (correct _ _ _).mp ⟨t+m,by rwa [run_add]⟩
  intro e
  exact ⟨due j-t,by rw [←run_add,Nat.add_sub_of_le h];exact (first e).1⟩

theorem heldAt (h : j≤i) (g : n≤j) (l : d≤25) (b : Bool) :
    run (seed i j b) (age n d) (point j n d)=spin b n := by
  have a := (cutAt (Nat.le_trans g h) g l (b:=b)
    (s:=run (seed i j b) (age n d)) (fun _ _=>rfl)).1
  rw [later (by unfold age clock due;omega),verdict,and_iff_right h,and_iff_right h] at a
  let v := run (seed i j b) (age n d) (point j n d)
  by_cases z : v=spin b n
  · exact z
  have q : v=(!spin b n) := by
    cases e : spin b n <;> cases f : v <;> simp_all only [Bool.not_true,Bool.not_false,
      ne_eq,not_true_eq_false]
  change spin b j=false ↔ spin v (j-n)=false at a
  rw [q,opposite,spinMore,Nat.add_sub_of_le g] at a
  cases e : spin b j <;> simp [e] at a

theorem changed (h : j≤i) (g : n≤j) (l : d≤25) (b : Bool) :
    let z := run (seed i j b) (age n d)
    let k := point j n d
    detector.eventually (replace z k (!(z k))) ↔ ¬stops (input i j b) := by
  let z := run (seed i j b) (age n d)
  let k := point j n d
  let u := replace z k (!(z k))
  have w : ∀r<k,u r=z r := fun r e => if_neg (by omega)
  have e : u k=(!spin b n) := by
    unfold u z k
    rw [replace,if_pos rfl,heldAt h g l b]
  have v := (cutAt (Nat.le_trans g h) g l (b:=b) (s:=u) w).1
  change detector.eventually u ↔ j≤i ∧ spin (u k) (j-n)=false at v
  change detector.eventually u ↔ _
  rw [v,e,opposite,spinMore,Nat.add_sub_of_le g,verdict]
  cases spin b j <;> simp [h]

end Rule30.MovingReel.Bead
