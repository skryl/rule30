import Rule30.TrackSpoolSpindlePortalShadeBinaryCount

/-!
An aligned end and the rank cell act together. On an even-distance
rank the marker writes into that cell. On an odd-distance rank the
stored digit can block the marker at the next cell. This is one
ordinary orbit, with no intervention at detection.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v₀ : List Op} {a : Bool} {r : Nat}

def sideBit (k : Nat) (s : Bool) := decide (rank k%2=1) && s
def hit (k : Nat) := index k+2
def point (k m : Nat) := ticks k*m+offset k
def command (k i m : Nat) (s : Bool) := sideBit k s || terminal k i m

theorem delta {y : Tape} (w : ∀j<d,x j=y j) (t : Nat) :
    (steps x t d ^^ steps y t d)=(x d ^^ y d) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have p := through w t
    rw [steps,steps,←ih]
    match d with
    | 0 => rfl
    | 1 =>
      rw [push,push,p 0 (by omega)]
      exact (by decide : ∀a b c : Bool,(a ^^ c ^^ (b ^^ c))=(a ^^ b)) _ _ _
    | j+2 =>
      rw [push,push,p (j+1) (by omega),p j (by omega)]
      exact (by decide : ∀a b c : Bool,(a ^^ c ^^ (b ^^ c))=(a ^^ b)) _ _ _

theorem atRank (p : 0<k) (l : 2≤n) (h : Future x n (Front.input a))
    (w : Blank x n (rank k)) :
    steps x (offset k) (n+rank k)=(x (n+rank k) ^^ decide (rank k%2=0)) := by
  let y : Tape := fun i=>if i<n+rank k then x i else false
  have z : ∀i<n+rank k,x i=y i := fun _ u=>(if_pos u).symm
  have v := Race.Guard.agree l h (fun i e=>z i (by omega))
  have b : Blank y n (rank k+1) := by
    intro j e
    rw [show y (n+j)=(if n+j<n+rank k then x (n+j) else false) from rfl]
    split
    · exact w _ (by omega)
    rfl
  have t := delta z (offset k)
  rw [show y (n+rank k)=false from if_neg (by omega),Bool.xor_false] at t
  have e : steps y (offset k) (n+rank k)=decide (rank k%2=0) := by
    obtain ⟨s,r,_⟩ := place p
    unfold offset
    unfold index at s r
    by_cases f : rank k%2=0
    · rw [decide_eq_true f,show rank k=2*(gap k+1)+0 by omega]
      exact Front.tip v b 0 (by decide) (by omega)
    rw [decide_eq_false f,show rank k=2*gap k+1 by omega]
    exact Front.side v b (by omega)
  rw [e] at t
  exact (by decide : ∀a b c : Bool,(a ^^ b)=c → a=(c ^^ b)) _ _ _ t

theorem neighbor (p : 0<k) (l : 2≤n) (h : Future x n (Front.input a))
    (w : Blank x n (rank k)) :
    steps x (offset k) (n+index k+1)=sideBit k (x (n+rank k)) := by
  obtain ⟨s,r,_⟩ := place p
  by_cases f : rank k%2=1
  · rw [Nat.add_assoc,show index k+1=rank k by unfold index at *;omega,atRank p l h w,
      sideBit,decide_eq_true f,decide_eq_false (by omega),Bool.true_and,Bool.xor_false]
  rw [sideBit,decide_eq_false f,Bool.false_and,Nat.add_assoc]
  exact Front.side (t:=gap k) h w (by unfold index at *;omega)

theorem writes (p : 0<k) (l : 2≤n) (s : 2^k*m≤i)
    (h : Future x n (signal i (phase false i))) (w : Blank x n (rank k)) :
    let b := steps x (ticks k*m) (n+rank k)
    let t := point k m
    steps x t (n+rank k)=(b ^^ decide (rank k%2=0)) ∧
    steps x (t+1) (n+hit k)=(steps x t (n+hit k) ^^ command k i m b) := by
  obtain ⟨_,v,u,_⟩ := segment (u:=mark (phase false i)) (i:=i) h w s
  have g := stage p s v
  have y := neighbor p l g u
  have z := atRank p l g u
  rw [←steps_add] at y z
  dsimp only [point]
  refine ⟨z,?_⟩
  rw [steps,hit,←Nat.add_assoc n,push,y,command]
  exact congrArg (fun t=>steps x (ticks k*m+offset k) (n+index k+2) ^^
    (sideBit k (steps x (ticks k*m) (n+rank k)) || t)) (detects p s h w).1

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
