import Rule30.TrackSpoolSpindlePortalRegister

/-!
At every layer the generated low bit acts on the next layer.
The previous target persists or flips after one low half-period,
according to the generated low bit and one fixed orientation per
layer. Both directions of the branch occur on the same trajectory.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

def lo (j : Nat) (y : Row) := y (q.tap j)
def hi (j : Nat) (y : Row) := y (q.tap (j+1))
def bias (j : Nat) := hi j (q.stream (2^j))
def changeAt (j : Nat) (y : Row) := lo j y ^^ bias j

theorem quantum (j m : Nat) : 2^j*(m+1)=2^j*m+2^j := Nat.mul_succ ..
theorem double (j m : Nat) : 2^j*(m+2)=2^j*m+2^(j+1) := by
  rw [Nat.mul_add,Nat.pow_succ]

theorem transition (j m : Nat) :
    hi j (q.stream (2^j*(m+1))) =
      (hi j (q.stream (2^j*m)) ^^ changeAt j (q.stream (2^j*m))) := by
  unfold changeAt lo hi
  induction m with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_one,q.starts,q.starts,Bool.false_xor,Bool.false_xor]
    rfl
  | succ m ih =>
    rw [double,show 2^j*m+2^(j+1)=2^j*m+2^(j+1)*1 by omega,q.stride,ih,
      quantum,show 2^j*m+2^j=2^j*m+2^j*1 by omega,q.stride]
    generalize q.stream (2^j*m) (q.tap j)=a
    generalize q.stream (2^j*m) (q.tap (j+1))=b
    cases a <;> cases b <;> cases bias j <;> decide

variable {x : Tape} {n i r s j m : Nat} {b : Bool}

theorem Loaded.advance (g : Loaded x n i b r) (l : visit (s+2^j)≤date i)
    (v : value r s=2^j*m) :
    lo j (atVisit x n s)=decide (m%2=1) ∧
    lo j (atVisit x n (s+2^j))=(!lo j (atVisit x n s)) ∧
    hi j (atVisit x n (s+2^j))=(hi j (atVisit x n s) ^^ changeAt j (atVisit x n s)) := by
  have u : visit s≤date i := by unfold visit at *;have := Nat.two_pow_pos j;omega
  have a := negative j
  have c := negative (j+1)
  have f : value r (s+2^j)=2^j*(m+1) := by
    rw [quantum,←v,value,←Nat.add_assoc,value]
  refine ⟨(g.carry j m u v).2,?_,?_⟩
  · have z := g.stride (s:=s) j 1 (by simpa)
    simpa only [lo,Nat.mul_one,decide_true,Bool.xor_true] using z
  unfold hi changeAt lo
  rw [g.seen l _ (by omega),g.seen u _ (by omega),g.seen u _ (by omega),f,v]
  exact transition j m

theorem Loaded.roundtrip (g : Loaded x n i b r) (l : visit (s+2^(j+1))≤date i) :
    lo j (atVisit x n (s+2^(j+1)))=lo j (atVisit x n s) ∧
    hi j (atVisit x n (s+2^(j+1)))=(!hi j (atVisit x n s)) := by
  constructor
  · simpa [lo,Nat.pow_succ] using g.stride (s:=s) j 2 (by rwa [←Nat.pow_succ])
  simpa [hi] using g.stride (s:=s) (j+1) 1 (by rwa [Nat.mul_one])


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
