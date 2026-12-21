import Rule30.BobbinLogicReturnCyclerTwinMass

/-! Two sweeps cannot sustain a charged five-to-one division.
To reach the target mass on the second sweep requires the maximum
possible number of output threes. That maximum gives zero shift. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
open Action (act below rep)
open Energy (mass threes)
open Affine (totalOf jump)
set_option Elab.async false
set_option maxHeartbeats 800000

theorem uniform (d : Digit) (e : d≠0) (w : Tape) :
    mass (rolls d w 5)=5*w.length ∧ threes (rolls d w 5)=w.length ∧
      (rolls d w 5).length=5*w.length := by
  have one : ∀d i : Digit,d≠0 →
      mass (rolls d [i] 5)=5 ∧ threes (rolls d [i] 5)=1 := by decide +kernel
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i w ih =>
    have h := one d i e
    simp only [rolls,Normal.move,List.map_append,List.map_cons,List.map_nil,List.append_nil,
      List.length_append,List.length_cons,List.length_nil,List.length_map,mass.join,threes.join,
      mass,threes] at ih h ⊢
    omega

theorem threeBound (w : Tape) (p : Digit) :
    threes (Branch.sec w p)+threes w≤w.length := by
  have low : ∀p r : Digit,threes (put p r)+(if r=3 then 1 else 0)≤1 := by decide
  induction w generalizing p with
  | nil => exact Nat.le_refl _
  | cons r w ih =>
    rw [Energy.first,threes.join,threes,List.length_cons]
    have e := ih (next p r)
    have t := low p r
    omega

theorem modJump (w : Tape) : (totalOf jump w).val=threes w%5 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [totalOf,threes]
    change ((jump d).val+(totalOf jump w).val)%5=_
    rw [ih,Nat.add_mod (if d=3 then 1 else 0)]
    exact congrArg (fun x => (x+threes w%5)%5)
      ((show ∀i : Digit,(jump i).val=(if i=3 then 1 else 0)%5 by decide) d)

theorem notTwo {p q : Digit} {u : Tape} (h : Active 5 [p,q] u)
    (e : (send 0 u).write≠0) : False := by
  let v := rolls (send 0 u).write (send p u).ones 5
  have r : u=Branch.sec v q := (probeOf h).2
  have l : (send p u).ones.length=mass u := mass.length u p
  obtain ⟨a,b,c⟩ := uniform _ e (send p u).ones
  change mass v=_ at a
  change threes v=_ at b
  change v.length=_ at c
  have d := Energy.balance v q
  have j := threeBound v q
  rw [←r] at d j
  have k : threes u=4*mass u := by omega
  obtain ⟨n,y⟩ := divisible h e
  apply e
  apply Fin.ext
  rw [delta,modJump,k,y]
  change _=0
  omega

theorem short {h : Nat} (g : Charged 5 h) : 3≤h := by
  obtain ⟨s,u,l,⟨p,t,w,rfl,_,_⟩,a,b⟩ := g
  cases t with
  | nil => exact False.elim (longer a b rfl)
  | cons q t =>
    cases t with
    | nil => exact False.elim (notTwo a b)
    | cons i t => simp only [List.length_cons] at l;omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
