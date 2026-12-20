import Rule30.CoarseCollapse

/-!
A flip at the first exterior cell reaches the eastern bit for
some background at every positive duration. Earlier contributions
can cancel. The last contribution can always be changed by itself.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable (g : Corner)

def response (z : Tape) (t : Nat) : Bool :=
  motion g z t (fun _ => false) 0 ^^ motion g (put z 0 true) t (fun _ => false) 0

theorem last (z : Tape) (t : Nat) :
    response g z (t+1)=(response g z t ^^ (field g z t 1 == g.v)) := by
  have one : field g (put z 0 true) t 1=field g z t 1 :=
    cone g t 1 fun k lo _ => put_other (by omega) _ _
  simp only [response,motion,act,drive,key,permute,one]
  rw [←left_diff g (field g z t 0)]
  exact (show ∀a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d))
    by decide) _ _ _ _

theorem exposed (t : Nat) : ∃z,response g z (t+1)=true := by
  obtain ⟨z,h⟩ := assign g (fun i => (2*t-i)/2) (fun _ => g.u) 0 (2*t+1)
  let w := put z (1+2*t) true
  have e : field g w t 1= !field g z t 1 := by
    apply fast
    intro r lt
    simpa only [show (2*t-(1+2*(t-r)-1))/2=r by omega]
      using h (1+2*(t-r)-1) (by omega) (by omega)
  have swap : put w 0 true=put (put z 0 true) (1+2*t) true := by
    funext i
    by_cases q : i=0
    · subst i
      simp [w,Controlled.put,show 0≠1+2*t by omega]
    rw [put_other q]
    by_cases b : i=1+2*t
    · subst i
      simp [w,put_other (show 1+2*t≠0 by omega)]
    rw [put_other b,put_other q]
    exact put_other b _ _
  have s : response g w t=response g z t := by
    rw [response,swap,past _ _ _ _ (by omega),response]
    rw [past _ _ _ _ (by omega)]
  cases a : response g z (t+1)
  · refine ⟨w,?_⟩
    rw [last,s,e]
    rw [last] at a
    revert a
    generalize response g z t=b
    generalize field g z t 1=c
    generalize g.v=d
    cases b <;> cases c <;> cases d <;> decide
  exact ⟨z,a⟩

end Rule30.Coarse
