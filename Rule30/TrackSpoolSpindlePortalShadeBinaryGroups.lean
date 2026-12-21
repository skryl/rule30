import Rule30.TrackSpoolSpindlePortalShadeBinary

/-!
All quotient words are carried by the same input. No reset is made
between groups. Each power of two consumes as many pulses, reaching
a fresh physical occurrence of the quotient signal with the initial
register prefix restored.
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

theorem merge (u : Trace) (a b : Nat) :
    many u (a+b)=many u a++many u b := by
  rw [many,many,many,Nat.add_comm,append_train,List.reverse_append]

theorem collect (k m : Nat) : many clock (2^k*m)=many (group k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm,merge,ih,more];rfl

theorem pass (h : Future x n (many (group k) m++u)) (w : Blank x n (rank k)) :
    let y := steps x (ticks k*m)
    Future x (n+rank k) (many (wall k) m) ∧ Future y n u ∧
    Blank y n (rank k) ∧ y (n+rank k)=(x (n+rank k) ^^ odd m) := by
  induction m generalizing x with
  | zero =>
    exact ⟨rfl,h,w,Bool.xor_false _ |>.symm⟩
  | succ m ih =>
    rw [more,List.append_assoc] at h
    obtain ⟨p,q,e,f⟩ := once h w
    obtain ⟨v,g,l,r⟩ := ih q e
    dsimp only
    rw [more,Nat.mul_succ,Nat.add_comm (_*_ : Nat),steps_add,r,f]
    rw [←sizeWall k] at v
    have z : odd (m+1)=(!odd m) := by
      by_cases l : m%2=1 <;> simp [odd,l,show (m+1)%2=1 ↔ m%2≠1 by omega]
    exact ⟨p.join v,g,l,by rw [z];cases x (n+rank k) <;> cases odd m <;> rfl⟩

theorem segment (h : Future x n (many clock i++u)) (w : Blank x n (rank k))
    (l : 2^k*m≤i) :
    let y := steps x (ticks k*m)
    Future x (n+rank k) (many (wall k) m) ∧
    Future y n (many clock (i-2^k*m)++u) ∧
    Blank y n (rank k) ∧ y (n+rank k)=(x (n+rank k) ^^ odd m) := by
  apply pass (u:=many clock (i-2^k*m)++u) _ w
  rw [←List.append_assoc,←collect,←merge,Nat.add_sub_of_le l]
  exact h

theorem quotient (h : Future x n (many clock i++u)) (w : Blank x n (rank k)) :
    let y := steps x (ticks k*(i/2^k))
    Future x (n+rank k) (many (wall k) (i/2^k)) ∧
    Future y n (many clock (i%2^k)++u) ∧
    Blank y n (rank k) ∧ y (n+rank k)=(x (n+rank k) ^^ odd (i/2^k)) := by
  rw [Nat.mod_eq_sub_mul_div]
  exact segment h w (Nat.mul_div_le i (2^k))

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
