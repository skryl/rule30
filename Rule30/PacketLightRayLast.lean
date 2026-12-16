import Rule30.PacketLightRay
import Rule30.CompassPulseMask

/-! At the final high, the last programmed right-moving ray is the
eastern edge of the patch. Its neighbor blinks. A single diagnostic
change at the read date cannot reach a destination on the fastest
westward path if the adjacent cell is high. -/
namespace Rule30.Diagonal.Packets.Ray
open Rotor.Front.Pair.Compass.Pulse (dark update)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (r : Ray)

theorem untouched (x : Row) (v : Nat → Bool) (j n : Nat) (i : Int)
    (e : ∀k,j≤k → k<j+n → i≠r.edge k) : r.write x v j n i=x i := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [write,force,if_neg (e j (by omega) (by omega))]
    exact ih _ (fun k l b => e k (by omega) (by omega))

theorem empty (v : Nat → Bool) (j n : Nat) (e : ∀k,j≤k → v k=false) :
    r.write (fun _ => false) v j n=(fun _ => false) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [write,ih _ (fun k l => e k (by omega))]
    funext i
    simp [force,e j (by omega),r.silence (fun _ => false) j (fun _ _ => rfl)]

theorem final (v : Nat → Bool) (j n k : Nat) (l : j≤k) (u : k<j+n)
    (a : v k=true) (e : ∀m,k<m → v m=false) :
    let x := r.write (fun _ => false) v j n
    x (r.edge k)=true ∧ (∀i>r.edge k,x i=false) ∧ x (r.edge k-1)=false := by
  have g := r.untouched (fun _ => false) v j n (r.edge k-1)
    (fun _ _ _ => by unfold edge;omega)
  refine ⟨?_,?_,g⟩
  · clear g
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      by_cases b : k=j
      · subst j
        rw [write,r.empty _ _ _ (fun m h => e _ (by omega)),force,if_pos rfl,
          r.silence (fun _ => false) _ (fun _ _ => rfl),a]
        rfl
      rw [write,force,if_neg (by unfold edge;omega)]
      exact ih _ (by omega) (by omega)
  clear g
  intro i f
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases b : k=j
    · subst j
      rw [write,r.empty _ _ _ (fun m h => e _ (by omega)),force,if_neg (by omega)]
    rw [write,force,if_neg (by unfold edge at *;omega)]
    exact ih _ (by omega) (by omega)

theorem adjacent {x : Row} {i : Int} (a : x i=true) (e : ∀m>i,x m=false)
    (g : x (i-1)=false) (t : Nat) :
    run x t (i+t-1)=decide (t%2=1) := by
  rw [show i+t-1=i-1+t by omega,←Ruler.frame]
  induction t with
  | zero => simp [Ruler.origin,g]
  | succ t ih =>
    rw [update,Int.sub_add_cancel,(dark e t).1,a,ih]
    by_cases h : t%2=1
    · simp [h,show (t+1)%2≠1 by omega]
    simp [h,show (t+1)%2=1 by omega]

theorem stopped {x y : Row} {i : Int} (e : ∀m<i,x m=y m) (a : x (i-1)=true)
    (d : Nat) (p : 0<d) : run x d (i-d)=run y d (i-d) := by
  have b : ∀m<i,step x m=step y m := by
    intro m l
    rw [step,step,e _ (by omega),←e _ l]
    by_cases h : m=i-1
    · simp [h,a,localRule]
    rw [e (m+1) (by omega)]
  rw [show d=1+(d-1) by omega,run_add,run_add y]
  exact light_cone (fun m _ h => b m (by omega))

end Rule30.Diagonal.Packets.Ray
