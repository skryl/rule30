import Rule30.HiddenFollowWanderSpeed

/-!
Each command updates the same moving register. The subsequent 73
returns on a common rail contribute 2,482 extra ticks exactly when
the new register value is low. This is the time needed to shift to
one further table entry in physical coordinates.
-/
namespace Rule30.HiddenFollow.Phase.Wander.Count
open Speed (line rate zone)
open Unary (Op)

def operation (b : Bool) : Op := if b then .invert else .hold

def copies (a : Op) (n : Nat) := List.replicate n (Cmd.op a)
def one (b : Bool) := Cmd.op (operation b) :: (line 73 ++ copies .hold 7)
def runBits : List Bool → List Cmd
  | [] => []
  | b::v => one b ++ runBits v

def count (d : Bool) : List Bool → Nat
  | [] => 0
  | b::v => (!(d ^^ b)).toNat + count (d ^^ b) v

def store (d : Bool) : Op := if d then .one else .zero
def bank : List Bool → List Cmd
  | [] => []
  | d::v => .op (store d) :: .op .hold :: bank v

theorem copies_size (a : Op) (n : Nat) (d : Bool) :
    space (copies a n)=4983*n ∧ shift (copies a n)=32*n ∧ time d (copies a n)=3742*n := by
  induction n generalizing d with
  | zero => simp [copies,space,shift,time]
  | succ n ih =>
    rw [copies,List.replicate_succ]
    change space (.op a::copies a n)=_ ∧ shift (.op a::copies a n)=_ ∧ time d (.op a::copies a n)=_
    rw [space,shift,time,(ih d).1,(ih d).2.1,(ih _).2.2,Cmd.space,Cmd.phase,Cmd.ticks]
    omega

theorem complementary (d : Bool) (v : List Bool) :
    count d v+count (!d) v=v.length := by
  induction v generalizing d with
  | nil => rfl
  | cons b v ih =>
    rw [count,count,List.length_cons,show ((!d) ^^ b)=(!(d ^^ b)) by cases b <;> cases d <;> rfl]
    have z := ih (d ^^ b)
    cases e : d ^^ b <;> rw [e] at z <;>
      simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] at z ⊢ <;> omega

theorem change (a d : Bool) : (Cmd.op (operation a)).apply d=(d ^^ a) := by
  cases d <;> cases a <;> rfl

theorem phase (n : Nat) : shift (line n)=45*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line,(algebra true _ _).2.1,ih,show shift Speed.pair=45 by rfl]
    omega

theorem maintain (d : Bool) (n : Nat) : value d (copies .hold n)=d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.replicate_succ,value]
    exact ih

theorem cell (b d : Bool) :
    space (one b)=490785 ∧ shift (one b)=3541 ∧ value d (one b)=(d ^^ b) ∧
    time d (one b)=366685+2482*(!(d ^^ b)).toNat := by
  have z := zone (d ^^ b) 73
  obtain ⟨w,e,r,t,_⟩ := algebra (d ^^ b) (line 73) (copies .hold 7)
  obtain ⟨a,l,q⟩ := copies_size .hold 7 (d ^^ b)
  rw [one,space,shift,value,time,change,r,t,w,e,z.1,z.2.1,z.2.2,phase,maintain,a,l,q,
    Cmd.space,Cmd.phase,Cmd.ticks]
  cases d ^^ b <;> decide

theorem path (v : List Bool) (d : Bool) :
    space (runBits v)=490785*v.length ∧ shift (runBits v)=3541*v.length ∧
    time d (runBits v)=366685*v.length+2482*count d v := by
  induction v generalizing d with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b v ih =>
    obtain ⟨w,p,c,t,_⟩ := algebra d (one b) (runBits v)
    obtain ⟨x,y,z,q⟩ := cell b d
    obtain ⟨s,a,l⟩ := ih (d ^^ b)
    rw [runBits,w,p,t,x,y,z,q,s,a,l,count,List.length_cons]
    omega

theorem bank_size (v : List Bool) (d : Bool) :
    space (bank v)=9966*v.length ∧ shift (bank v)=64*v.length ∧ time d (bank v)=7484*v.length := by
  induction v generalizing d with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b v ih =>
    rw [bank,space,space,shift,shift,time,time,(ih d).1,(ih d).2.1,(ih _).2.2,
      Cmd.space,Cmd.space,Cmd.phase,Cmd.phase,Cmd.ticks,Cmd.ticks,List.length_cons]
    omega

theorem locate (v : List Bool) (d : Bool) (n : Nat) (l : n<v.length) :
    ∃u w,bank v=u++Cmd.op .hold::w ∧ space u=9966*n+4983 ∧
      time d u=7484*n+3742 ∧ value d u=v[n] := by
  induction v generalizing n d with
  | nil => simp at l
  | cons b v ih =>
    cases n with
    | zero =>
      refine ⟨[.op (store b)],bank v,rfl,rfl,rfl,?_⟩
      cases b <;> rfl
    | succ n =>
      rw [List.length_cons] at l
      obtain ⟨u,w,y,q,t,f⟩ := ih b n (by omega)
      refine ⟨.op (store b):: .op .hold::u,w,?_,?_,?_,?_⟩
      · rw [bank,y];rfl
      · rw [space,space,Cmd.space,Cmd.space,q];omega
      · rw [time,time,Cmd.ticks,Cmd.ticks,
          show (Cmd.op .hold).apply ((Cmd.op (store b)).apply d)=b by cases b <;> rfl,t]
        omega
      rw [value,value,show (Cmd.op .hold).apply ((Cmd.op (store b)).apply d)=b by
        cases b <;> rfl,List.getElem_cons_succ]
      exact f

end Rule30.HiddenFollow.Phase.Wander.Count
