import Rule30.GridRevisitMajorityTrailPhaseRead
import Rule30.RingPhysical

/-!
A single shared continuation can distinguish any two different same-size words and hand off to a fresh register program. Its choice may depend on the pair being separated.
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

namespace Trail.Phase
variable {x y : Tape} {u v : List Bool} {k n d : Nat}

theorem initial (h : x k≠y k) : state (push x) (k+1)≠state (push y) (k+1) := by
  intro e
  have a : (state (push x) (k+1)).bit=x k := congrFun (RingScan.recover _) _
  have b : (state (push y) (k+1)).bit=y k := congrFun (RingScan.recover _) _
  exact h (a.symm.trans ((congrArg Carry.bit e).trans b))

theorem mismatch (h : steps x d k ≠ steps y d k) :
    ∃p : Trace,∃a b : Carry,p.length≤d ∧ a≠b ∧
    Future x (k+1) (p++[a]) ∧ Future y (k+1) (p++[b]) := by
  induction d generalizing x y with
  | zero =>
    exact ⟨[],_,_,Nat.le_refl _,initial h,future_cons.mpr ⟨rfl,rfl⟩,future_cons.mpr ⟨rfl,rfl⟩⟩
  | succ d ih =>
    by_cases e : state (push x) (k+1)=state (push y) (k+1)
    · rw [Nat.add_comm,steps_add,steps_add] at h
      obtain ⟨p,a,b,t,z,f,g⟩ := ih (x:=push x) (y:=push y) h
      exact ⟨_::p,a,b,Nat.succ_le_succ t,z,
        future_cons.mpr ⟨e,f⟩,future_cons.mpr ⟨rfl,g⟩⟩
    exact ⟨[],_,_,Nat.zero_le _,e,
      future_cons.mpr ⟨rfl,rfl⟩,future_cons.mpr ⟨rfl,rfl⟩⟩

theorem suffix (u : List Bool) (s : Tape) :
    drop (load u s) (span u.length)=s := Rec.tail _ _ _

theorem reaches (u : List Bool) (s : Tape) :
    ∀i<span u.length,tape u i=load u s i := fun _ l=>(if_pos l).symm

theorem bridge (hn : 3≤n) (h : steps x d (n-1) ≠ steps y d (n-1)) (s : Tape) :
    ∃t : Tape,∃m j,∃b : Bool,n+137≤m ∧ m≤n+138 ∧ j≤d+85 ∧
      served (Rec.concat x n t) s m j b ∧ served (Rec.concat y n t) s m j (!b) := by
  obtain ⟨p,a,c,w,ne,f,g⟩ := mismatch h
  rw [show n-1+1=n by omega] at f g
  obtain ⟨r,l,k,e⟩ := diverge ne
  refine ⟨install p r s,port n r+138,p.length+85,!(digit r a),?_,?_,by omega,?_,?_⟩
  · unfold port;split <;> omega
  · unfold port;split <;> omega
  · exact launch hn (Race.Guard.agree (by omega) f (fun _ i=>(if_pos i).symm)) r l (Rec.tail _ _ _)
  rw [Bool.not_not,e]
  exact launch hn (Race.Guard.agree (by omega) g (fun _ i=>(if_pos i).symm)) r k (Rec.tail _ _ _)

theorem drive (eq : u.length=v.length) (ne : u≠v) (s : Tape) :
    ∃t : Tape,∃m j,∃b : Bool,span u.length+137≤m ∧ m≤span u.length+138 ∧
      j<2^u.length+85 ∧ served (load u t) s m j b ∧ served (load v t) s m j (!b) := by
  cases u with
  | nil => cases v <;> simp_all
  | cons a u =>
    cases v with
    | nil => simp at eq
    | cons c v =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at eq
      by_cases small : u.length=0
      · have ul : u=[] := List.length_eq_zero_iff.mp small
        have vl : v=[] := List.length_eq_zero_iff.mp (eq.symm.trans small)
        subst u;subst v
        have z : 2≤span [a].length := by decide +revert
        refine ⟨Raw.load s,span [a].length+138,85,!a,by omega,Nat.le_refl _,by decide +revert,?_,?_⟩
        · have f := Raw.run z (suffix [a] (Raw.load s))
          rw [show span [a].length-1=pin [].length from rfl,put] at f
          exact f
        have g := Raw.run (show 2≤span [c].length from z) (suffix [c] (Raw.load s))
        rw [show span [c].length-1=pin [].length from rfl,put] at g
        have p : (!c)=(!(!a)) := by simp only [ne_eq,List.cons.injEq,and_true] at ne;revert ne;cases a <;> cases c <;> decide
        rw [←p]
        exact g
      obtain ⟨i,hi,e⟩ := observe (u:=a::u) (v:=c::v) rfl (by rw [List.length_cons,eq]) ne
      have p : 3≤span (u.length+1) := by
        cases u with
        | nil => exact False.elim (small rfl)
        | cons b u =>
          rw [span]
          have low : ∀j,1≤pin j := by
            intro j;induction j with
            | zero => rw [origin];exact Nat.le_refl _
            | succ j ih => have h:=inc j;omega
          rw [List.length_cons];have h:=inc u.length;have q:=low u.length;omega
      obtain ⟨t,m,j,z,f,g,h,w⟩ := bridge (d:=i) (x:=tape (a::u)) (y:=tape (c::v)) p e s
      simp only [load,List.length_cons,←eq]
      exact ⟨t,m,j,z,f,g,by omega,w⟩

end Trail.Phase

end Rule30.Grid.Revisit.Majority
