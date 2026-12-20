import Rule30.GridRevisitMajorityTrailRun

/-!
All sixteen delayed states are physically separable. Each pair admits a common continuation that makes their difference drive ordinary register operations.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}

def different : Trace → Trace → Bool
  | a::u,b::v => !(a==b) || different u v
  | _,_ => false

theorem split (e : different u v=true) :
    ∃p a b y z,a≠b ∧ u=p++a::y ∧ v=p++b::z := by
  induction u generalizing v with
  | nil => cases v <;> contradiction
  | cons a u h =>
    cases v with
    | nil => contradiction
    | cons b v =>
      by_cases q : a=b
      · subst b
        obtain ⟨p,l,r,y,z,t,w,f⟩ := h (v:=v) (by simpa [different] using e)
        exact ⟨a::p,l,r,y,z,t,by rw [w]; rfl,by rw [f]; rfl⟩
      exact ⟨[],a,b,u,v,q,rfl,rfl⟩

theorem independent (r q : Word) (d : r≠q) : different (marker r) (marker q)=true := by
  decide +revert +kernel

theorem separate (hn : 3≤n) (r q : Word) (d : r≠q) (i : Nat) (s : Tape) :
    ∃t : Tape,∃m k,∃b : Bool,
      (∀x, Ready x n i r → drop x n=t → served x s m (12*i+k) b) ∧
      (∀y, Ready y n i q → drop y n=t → served y s m (12*i+k) (!b)) := by
  obtain ⟨p,a,b,l,g,c,w,v⟩ := split (independent r q d)
  obtain ⟨t,m,z,f,e⟩ := distinguish hn c p s
  refine ⟨reserve i t,m,p.length+85,z,?_,?_⟩
  · intro x h u
    have y := h.mark.future
    rw [w] at y
    have a := f _ _ y (by rw [Repeat.before,show trace _ _ _=stack i from h.pulses,u,reserve,Repeat.packed])
    rw [served,steps_add];exact a
  · intro x h u
    have y := h.mark.future
    rw [v] at y
    have a := e _ _ y (by rw [Repeat.before,show trace _ _ _=stack i from h.pulses,u,reserve,Repeat.packed])
    rw [served,steps_add];exact a

end Trail

end Rule30.Grid.Revisit.Majority
