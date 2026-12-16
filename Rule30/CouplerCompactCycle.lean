import Rule30.CouplerCompactLimit
import Rule30.Cascade

/-! A cycle preserves the first n cells east of the Flare exterior.
At each ordinary tick the next, external, bit can be chosen afresh.
These choices need not come from one autonomous continuation. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}

structure Loop (r : Nat → Row) (a : Int) (n m : Nat) : Prop where
  positive : 0<m
  start : Ready (r 0) a
  high : ∀j<m,r (11*j) (a+3)=true
  rule : ∀t<11*m,Same a n (step (r t)) (r (t+1))
  closes : Same a n (r (11*m)) (r 0)

def Cycle (a : Int) (n : Nat) := ∃m,m≤2^n ∧ ∃r,Loop r a n m

theorem matchWord (u : Ready x a) (v : Ready y a)
    (d : word x a n=word y a n) : Same a n x y := by
  intro i l
  by_cases p : i<a
  · rw [u.1.1 _ p,v.1.1 _ p]
  have e : (i-a).toNat<n := by omega
  rw [show i=a+↑(i-a).toNat by omega,←word_bit x a e,←word_bit y a e,d]

theorem extract (h : Survives x a (2^n)) : Cycle a n := by
  obtain ⟨u,v,l,b,e⟩ := Cascade.duplicate (2^n)
    (fun j => word (run x (11*j)) a n) (fun _ => short ..)
  have state (j : Nat) (g : j≤2^n) : Ready (run x (11*j)) a :=
    before h.1 (fun i w => h.2 i (by omega))
  refine ⟨v-u,by omega,fun t => run x (11*u+t),by omega,?_,?_,?_,?_⟩
  · exact state u (by omega)
  · intro j d
    have p := h.2 (u+j) (by omega)
    rw [Low,Nat.mul_add] at p
    cases f : run x (11*u+11*j) (a+3) with
    | true => rfl
    | false => exact False.elim (p f)
  · intro t _ i _
    rw [←Nat.add_assoc,run]
  dsimp only
  rw [show 11*u+11*(v-u)=11*v by omega]
  exact matchWord (state v b) (state u (by omega)) e.symm

theorem cutoff (g : ¬Cycle a n) (h : Ready x a) :
    ∃j,j<2^n ∧ FirstLow x a j := by
  have t : ∃j,j<2^n ∧ Low x a j := by
    apply Classical.byContradiction
    intro e
    exact g (extract ⟨h,fun j u w => e ⟨j,u,w⟩⟩)
  obtain ⟨k,l,v⟩ := t
  obtain ⟨j,m⟩ := firstLow (x:=x) (a:=a) ⟨k,v⟩
  have r : j≤k := Nat.le_of_not_gt (fun y => m.2 k y v)
  exact ⟨j,by omega,m⟩

end Rule30.Coupler.Wicket.Compact
