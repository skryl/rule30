import Rule30.PentaTollSwiftUniversal
import Rule30.PentaTollEyeLag

/-! Outstanding labels for any ordered Swift execution. The growing
instance needs arbitrarily many pending highs simultaneously. This
lower bound uses no assumptions about the scheduling of returns. -/
namespace Rule30.Penta.Toll.Swift
open Eye (generation)
open Station (machine template)
set_option Elab.async false

namespace Flow
variable {Q : Type} {f : Flow Q} {k j n m : Nat}

def backlog (f : Flow Q) (j : Nat) :=
  (Triad.beginAt f.s ++ f.gave 0 (f.width*j)).length - (f.got 0 j).length

/-- The order hypothesis also excludes early pickups. Only taps
from slots strictly before i may supply the input at i. -/
theorem Ordered.available (o : f.Ordered) (e : f.Consistent) (i : Nat) :
    (f.got 0 (i+1)).IsPrefix (Triad.beginAt f.s ++ f.gave 0 (f.width*i)) := by
  have covers (t : Nat) : ∃k j n,f.Cycle k j n ∧ j≤t ∧ t<j+n := by
    induction t with
    | zero =>
      obtain ⟨n,g⟩ := o.start e
      exact ⟨0,0,n,g,Nat.le_refl _,by have := g.advances;omega⟩
    | succ t ih =>
      obtain ⟨k,j,n,a,b,c⟩ := ih
      by_cases l : t+1<j+n
      · exact ⟨k,j,n,a,by omega,l⟩
      obtain ⟨m,g⟩ := a.next e o
      exact ⟨_,_,_,g,by omega,by have := g.advances;omega⟩
  obtain ⟨k,j,n,a,b,c⟩ := covers i
  have p : (f.got 0 (i+1)).IsPrefix (f.got 0 (j+n)) := Eye.interval _ _ c
  have r : (f.gave 0 (f.width*j)).IsPrefix (f.gave 0 (f.width*i)) :=
    Eye.interval _ _ (Nat.mul_le_mul_left _ b)
  have m := a.total
  unfold Cut at m
  rw [m] at p
  obtain ⟨w,d⟩ := r
  obtain ⟨v,g⟩ := p
  exact ⟨v++w,by rw [←List.append_assoc,g,List.append_assoc,d]⟩

theorem Cycle.balance (a : f.Cycle k j n) :
    Triad.beginAt f.s ++ f.gave 0 (f.width*j)=f.got 0 j ++ f.got j n := by
  have b := a.total
  rw [Cut,got,Eye.merge,Nat.zero_add] at b
  exact b.symm

theorem Cycle.follow (a : f.Cycle k j n) (e : f.Consistent)
    (b : f.Cycle (k+1) (j+n) m) :
    f.got (j+n) m=(Triad.read f.p (f.phase j) (f.got j n)).out := by
  have h := a.total
  unfold Cut at h
  apply List.append_cancel_left (as:=f.got 0 (j+n))
  rw [←b.balance,h,(e.sweep j n).2.1,gave,Nat.mul_add,Eye.merge,Nat.zero_add,List.append_assoc]

theorem Ordered.history (o : f.Ordered) (e : f.Consistent) (k : Nat) :
    ∃j n,f.Cycle k j n ∧ ∀t,
      generation f.p false (Triad.beginAt f.s) (k+t)=
        generation f.p (f.phase j) (f.got j n) t := by
  induction k with
  | zero =>
    obtain ⟨n,a⟩ := o.start e
    have g := a.total
    rw [Cut,Nat.mul_zero,Nat.zero_add,show f.gave 0 0=[] from rfl,List.append_nil] at g
    exact ⟨0,n,a,fun t => by rw [g,Nat.zero_add,e.zero]⟩
  | succ k ih =>
    obtain ⟨j,n,a,p⟩ := ih
    obtain ⟨m,b⟩ := a.next e o
    refine ⟨j+n,m,b,fun t => ?_⟩
    rw [show k+1+t=k+(t+1) by omega,p,generation,(e.sweep j n).1,a.follow e b]

/-- At instruction boundaries, the whole pending suffix is known. -/
theorem Ordered.load (o : f.Ordered) (e : f.Consistent) (k : Nat) :
    let s := iterateSource (Two.step f.p) f.s k
    ∃j n,k≤j ∧ f.got j n=Triad.beginAt s ∧ f.backlog j=(Triad.beginAt s).length := by
  obtain ⟨m,r,h⟩ := Eye.instructionAt f.p f.s k
  obtain ⟨j,n,b,g⟩ := o.history e m
  have a := g 0
  rw [Nat.add_zero,generation,h] at a
  refine ⟨j,n,Nat.le_trans r b.lower,a.symm,?_⟩
  rw [backlog,b.balance,List.length_append,←a]
  omega

def Unbounded (f : Flow Q) := ∀k : Nat,∃j,k≤j ∧ 2^k≤f.backlog j ∧
  ∀d,d<2^k → (f.got 0 (j+d)).length < (Triad.beginAt f.s ++ f.gave 0 (f.width*j)).length

theorem Ordered.unbounded (o : f.Ordered) (e : f.Consistent)
    (growth : ∀k,∃n,k≤n ∧ k≤(iterateSource (Two.step f.p) f.s n).x) :
    f.Unbounded := by
  intro k
  obtain ⟨n,l,r⟩ := growth (k+1)
  obtain ⟨j,_,h,_,a⟩ := o.load e n
  have b := Nat.le_trans (Nat.le_add_right _ _) (Eye.massBound (iterateSource (Two.step f.p) f.s n))
  have m := Nat.pow_le_pow_right (show 0<2 by decide) r
  rw [Nat.pow_succ] at m
  have y : 2^k≤f.backlog j := by omega
  refine ⟨j,by omega,y,?_⟩
  intro d v
  rw [got,Eye.merge,List.length_append,Nat.zero_add]
  unfold backlog got at y
  have := Eye.capacity f.input f.incoming j d
  omega

end Flow

theorem Sender.growth {Q : Type} (u : Sender Q) (m : Station.Driver Q)
    (p : u.p=m.p) (s : u.s=m.s) {x : Row} (e : Fits x u.program)
    (o : (u.flow x).Ordered) (g : Eye.Grows m) : (u.flow x).Unbounded := by
  apply o.unbounded (u.consistent e)
  change ∀k,∃n,k≤n ∧ k≤(iterateSource (Two.step u.p) u.s n).x
  rw [p,s]
  exact g

theorem commonProgram (p : Two.CM.Table) (σ : Two.CM.State) :
    (sender (machine p σ)).program=(sender template).program := rfl

theorem backlog (x : Row) (e : Fits x (sender template).program)
    (g : FIFO Eye.growing (Eye.stage 0) x) :
    ((sender (machine Eye.growing (Eye.stage 0))).flow x).Unbounded := by
  rw [←commonProgram Eye.growing (Eye.stage 0)] at e
  let u := sender (machine Eye.growing (Eye.stage 0))
  have o := (order_iff Eye.growing (Eye.stage 0) x).mpr g
  exact u.growth (machine Eye.growing (Eye.stage 0)) rfl rfl e o Eye.interpreterGrows

end Rule30.Penta.Toll.Swift
