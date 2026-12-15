import Rule30.TwoFiveGuardedStream
import Rule30.PulseCycle

/-! Ultimately repeating operations have an ultimately periodic
physical input. One bit supplies the only difference between the two
initial states. The tape is computed without a time horizon. -/
namespace Rule30.Two.Feedback.Five.Guarded
open Rotor.Front (shift move)
open Rotor.Front.Pulse (extract same_window finite_unique eventuallyRepeats half_period)
open Ruler (frame)

theorem repeated {p : Stream} {i k : Nat} (h : ∀ j, i≤j → p (j+k)=p j) :
    tape p (i+k)=tape p i := by
  have eq (j : Nat) (hj : i≤j) (n : Nat) : build p (j+k) n=build p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [build,build,h _ hj,show j+k+1=j+1+k by omega,ih (j+1) (by omega)]
  funext j
  exact congrFun (eq i (Nat.le_refl _) _) j

theorem larger (p : Stream) (i k : Nat) : width p i+k≤width p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc i k 1,width]
    have := (p (i+k)).pos
    omega

theorem periodic (p : Stream) (q : Bool) (i k : Nat) (pos : 0<k)
    (h : ∀ j, i≤j → p (j+k)=p j) : eventuallyRepeats (seed p q) := by
  have gap := larger p i k
  apply half_period (time p (i+k)) (time p i) (width p (i+k)-width p i)
    (-(width p (i+k):Int)) (by omega)
  intro j lo
  let r := j+width p (i+k)
  have neg : r<0 := by unfold r;omega
  have a := (execute p q (i+k)).1 r neg
  have b := (execute p q i).1 r neg
  rw [repeated h,stage,after,shift,show r+ -↑(width p (i+k))=j by unfold r;omega] at a
  rw [stage,after,shift,show r+ -↑(width p i)=j+↑(width p (i+k)-width p i:Nat) by
    unfold r;omega] at b
  exact a.trans b.symm

def constant (d : Tile) (q : Bool) := seed (fun _ => d) q

theorem fixed_periodic (d : Tile) (q : Bool) : eventuallyRepeats (constant d q) :=
  periodic (fun _ => d) q 0 1 (by decide) (fun _ _ => rfl)

theorem feedback (d : Tile) (q : Bool) (j : Int) (hj : j< -(d.cells:Int)) :
    frame (constant d q) d.ticks j=constant d q (j+d.cells) := by
  have neg : j+d.cells<0 := by omega
  have e := (execute (fun _ => d) q 1).1 (j+d.cells) neg
  rw [stage,after,shift,time,time,width,width,Nat.zero_add,Nat.zero_add,
    show j+↑d.cells+ -↑d.cells=j by omega] at e
  rw [constant,e,seed,if_pos neg]
  exact congrFun (repeated (p:=fun _ => d) (i:=0) (k:=1) (fun _ _ => rfl)) _

def span (d : Tile) := max d.cells (2*d.ticks)

/-- A repeated window certifies the entire left tail. -/
theorem cycle_of_window (d : Tile) (q : Bool) (a r : Nat)
    (e : extract (constant d q) (-(d.cells:Int)-a) (span d)=
      extract (constant d q) (-(d.cells:Int)-a-r) (span d)) :
    ∀ j< -(d.cells:Int)-a, constant d q (j-r)=constant d q j := by
  let x := constant d q
  let b := -(d.cells:Int)-a
  have all (n : Nat) : ∀ j, b-n≤j → j<b+span d → x j=x (j-r) := by
    induction n with
    | zero =>
      intro j lo hi
      have u := same_window e j (by unfold b at lo;omega) hi
      rw [show j+(-(d.cells:Int)-↑a-↑r-(-(d.cells:Int)-↑a))=j-↑r by omega] at u
      exact u
    | succ n ih =>
      intro j lo hi
      by_cases prev : b-n≤j
      · exact ih j prev hi
      have guard : j< -(d.cells:Int) := by unfold b at *;omega
      have piece (i : Int) (low : j<i) (high : i≤j+span d) : x i=shift x (-↑r) i := by
        rw [shift,show i+ -↑r=i-↑r by omega]
        exact ih _ (by omega) (by omega)
      have cycle : frame x d.ticks j=frame (shift x (-↑r)) d.ticks j := by
        have short := piece (j+d.cells) (by have := d.pos;omega) (by unfold span;omega)
        unfold x at *
        rw [feedback d q j guard,move,shift,feedback _ _ _ (by omega),
          show j+ -↑r+↑d.cells=j+↑d.cells+ -↑r by omega]
        exact short
      have back := finite_unique (fun i low high => piece _ low (by unfold span;omega)) cycle
      rwa [shift,show j+ -↑r=j-↑r by omega] at back
  intro j hj
  have z := all (b-j).toNat j (by omega) (by unfold b;omega)
  exact z.symm

theorem bounded (d : Tile) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^span d ∧
      ∀ q j, j< -(d.cells:Int)-a → constant d q (j-r)=constant d q j := by
  let f (i : Nat) := extract (constant d false) (-(d.cells:Int)-i) (span d)
  obtain ⟨i,j,lt,lim,eq⟩ := Cascade.duplicate (2^span d) f
    (fun i => Rotor.Front.Pulse.extract_bound _ _ _)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  have u : ∀ t< -(d.cells:Int)-i, constant d false (t-↑(j-i:Nat))=constant d false t := by
    apply cycle_of_window
    rw [show -(d.cells:Int)-i-↑(j-i:Nat)= -↑d.cells-j by omega]
    exact eq
  intro q t ht
  rw [constant,seed,if_pos (by omega),seed,if_pos (by omega)]
  have h := u t ht
  rwa [constant,seed,if_pos (by omega),seed,if_pos (by omega)] at h

end Rule30.Two.Feedback.Five.Guarded
