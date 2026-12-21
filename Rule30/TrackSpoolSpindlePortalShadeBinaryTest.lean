import Rule30.TrackSpoolSpindlePortalShadeBinaryGroups

/-!
A physical test on the cut distinguishes the end of a whole number
of groups from every longer input. All tests use one site per group
at a fixed offset, independently of later traffic. For nonmultiples,
the final partial group reports continuation.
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

def gap (k : Nat) := (rank k-1)/2
def offset (k : Nat) := gap k+2
def index (k : Nat) := 2*gap k
def probe (x : Tape) (n k m : Nat) :=
  steps x (ticks k*m+offset k) (n+index k)
def pick (k : Nat) (q : Carry) := if rank k%2=0 then q.opened else q.bit
def terminal (k i m : Nat) := decide (i=2^k*m) ^^ odd (gap k)

theorem place (h : 0<k) :
    index k<rank k ∧ rank k≤index k+2 ∧ offset k≤ticks k+1 := by
  have r := bounds k
  unfold index offset gap
  omega

theorem stage (h : 0<k) (l : 2^k*m≤i)
    (p : Future x n (many clock (i-2^k*m)++mark (phase false i))) :
    Future x n (input (decide (i≠2^k*m))) := by
  by_cases z : i=2^k*m
  · have u : phase false i=false := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
      rw [z,Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      simp [phase]
    rw [z,Nat.sub_self,←z,u] at p
    rw [decide_eq_false (by omega)]
    exact (taken (u:=input false) (v:=(mark false).drop 2) p rfl).1
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 1≤i-2^k*m by omega)
  rw [e,Nat.add_comm 1,more,List.append_assoc] at p
  rw [decide_eq_true z]
  exact (taken (u:=input true) (v:=clock.drop 2)
    (taken (u:=clock) (v:=many clock j++mark (phase false i)) p rfl).1 rfl).1

theorem detects (h : 0<k) (l : 2^k*m≤i)
    (p : Future x n (signal i (phase false i))) (w : Blank x n (rank k)) :
    probe x n k m=terminal k i m ∧
    pick k (state (push (steps x (ticks k*m+offset k))) (n+rank k))=terminal k i m := by
  obtain ⟨_,v,u,_⟩ := segment (u:=mark (phase false i)) (i:=i) p w l
  have g := stage h l v
  have e := (place h).1
  have r := Front.travel (t:=gap k) g u e
  have a : probe x n k m=terminal k i m := by
    rw [probe,steps_add,offset,index,r,terminal]
    by_cases z : i=2^k*m <;> simp [z] <;> cases odd (gap k) <;> rfl
  refine ⟨a,?_⟩
  rw [←a,probe,pick,steps_add]
  have f := (place h).2.1
  split
  · have q : rank k=index k+2 := by unfold index at *;omega
    have t := Front.side (t:=gap k) g u (by unfold index at *;omega)
    unfold offset index
    rw [q,index,←Nat.add_assoc,Growth.decode,Nat.add_assoc,t]
    cases steps (steps x (ticks k*m)) (gap k+2) (n+2*gap k) <;> rfl
  have q : rank k=index k+1 := by unfold index at *;omega
  rw [q,←Nat.add_assoc]
  exact congrFun (RingScan.recover _) _

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
