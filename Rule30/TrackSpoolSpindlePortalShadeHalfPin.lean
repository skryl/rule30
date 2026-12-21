import Rule30.TrackSpoolSpindlePortalShadeHalf

/-!
After k complete pairs, the first slot has returned and the second
holds its old input XOR the low quotient digit. The remaining marker
or unpaired pulse then controls a real update of that second slot.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
variable {x : Tape} {n i : Nat} {a b : Bool} {u v : Trace}

theorem taken {k : Nat} (p : Future x n (u++v)) (e : u.length=k) :
    Future x n u ∧ Future (steps x k) n v := by
  rw [←e]
  have e := Live.split (u:=u.reverse) (a:=v) (by rwa [List.reverse_reverse] : Future x n _)
  rw [List.length_reverse,At,List.length_reverse] at e
  exact e

theorem pause {k : Nat} (p : Future x n (many u k++v)) (e : u.length=30)
    (f : ∀b,next u b=(b ^^ a)) :
    Future (steps x (30*k)) n v ∧ steps x (30*k) n=(x n ^^ (odd k && a)) := by
  induction k generalizing x with
  | zero =>
    refine ⟨p,?_⟩
    simp [odd];rfl
  | succ k ih =>
    rw [more,List.append_assoc] at p
    obtain ⟨g,r⟩ := taken p e
    have t := bit g
    rw [f,e] at t
    rw [show 30*(k+1)=30+30*k by omega,steps_add]
    have z := ih r
    rw [z.2,t,show odd (k+1)=(!odd k) by
      by_cases l : k%2=1 <;> simp [odd,l,show (k+1)%2=1 ↔ k%2≠1 by omega]]
    exact ⟨z.1,by cases x n <;> cases odd k <;> cases a <;> decide⟩

theorem loaded (p : Future x n (signal i (phase a i))) :
    let y := steps x (30*(i/2))
    Future y n (flag a (odd i)) ∧ y n=x n ∧ y (n+1)=(x (n+1) ^^ odd (i/2)) := by
  have t := divides p
  rw [paired] at p
  obtain ⟨u,k⟩ := pause p (a:=false) rfl (fun b=>by rw [(laws b).2.1,Bool.xor_false])
  obtain ⟨_,l⟩ := pause (u:=pair (x n)) (k:=i/2) (v:=residual a (x n) (odd i)) t
    (a:=true) (laws _).2.2.2.2 (fun b=>by cases b <;> cases x n <;> decide +kernel)
  rw [Bool.and_false,Bool.xor_false] at k
  rw [Bool.and_true] at l
  exact ⟨u,k,l⟩

theorem internal (p : Future x n (flag false b)) :
    state (push (steps x 1)) n=(if b then warm else cold) ∧
    steps x 3 n=(x n ^^ b) ∧ steps x 3 (n+1)=(!(x (n+1) ^^ (b && x n))) := by
  have f : Future x n ([hot,if b then warm else cold,if b then hot else warm]++
      (flag false b).drop 3) := by
    cases b <;> exact p
  obtain ⟨g,_⟩ := taken f rfl
  have r := (future_cons.mp (future_cons.mp g).2).1
  have u := bit g
  have v := bit (pushOne g)
  have e : ∀t a : Bool,
      next [hot,if t then warm else cold,if t then hot else warm] a=(a ^^ t) :=
    by decide +kernel
  have q : ∀t a c : Bool,
      next (issueBit [hot,if t then warm else cold,if t then hot else warm] a) c=
        (!(c ^^ (t && a))) := by decide +kernel
  rw [e] at u
  rw [q] at v
  cases b <;> exact ⟨r,u,v⟩

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
