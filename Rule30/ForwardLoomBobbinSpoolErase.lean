import Rule30.ForwardLoomBobbinSpoolGrowth

/-! At a completed return the generated Y is 00100. Replacing
it by 00000 erases exactly one original binary cell. The action
of the reserve and the two exposed clocks are unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open HiddenTile.Ivy.Fifo (Word line)
open Action (act below rep)

def erased (u z : Tape) := children (past u)++O++children z
def bumped (u z : Tape) := children (past u)++Y++children z

theorem single (u z : Tape) :
    ∃a b,bumped u z=a++true::b ∧ erased u z=a++false::b := by
  refine ⟨children (past u)++[false,false],[false,false]++children z,?_,?_⟩ <;>
    rw [List.append_assoc] <;> simp only [bumped,erased,List.append_assoc] <;> rfl

theorem subtract (u v z : Tape) (a : safe false u)
    (h : scan 4 (bumped u z)=⟨4,west u++core++0::v⟩) :
    scan 4 (erased u z)=⟨4,west u++core++v⟩ := by
  have k : scan 4 (children (past u))=⟨3,west u++core⟩ := origin u a
  have p (f : Word) :
      scan 4 (children (past u)++f++children z)=
        pre (west u++core) (pre (scan 3 f).ones (scan (scan 3 f).write (children z))) := by
    rw [List.append_assoc,scan.append,k]
    exact congrArg (pre _) (scan.append 3 _ _)
  rw [bumped,p] at h
  have b : (scan 3 (children z)).write=4 := congrArg State.write h
  have c : (scan 3 (children z)).ones=v := by
    have f : west u++core++0::(scan 3 (children z)).ones=west u++core++0::v :=
      congrArg State.ones h
    exact (List.cons.inj (List.append_cancel_left f)).2
  rw [erased,p,show scan 3 O=⟨3,[]⟩ by rfl]
  change pre (west u++core) (scan 3 (children z))=_
  change State.mk (scan 3 (children z)).write (west u++core++(scan 3 (children z)).ones)=_
  rw [b,c]

theorem gap (u v t : Tape) (m : Nat) :
    (view u v t m).ones.length+2^m≤(view u (0::v) t m).ones.length := by
  have a := (side (v:=[0]) rfl m).2
  rw [List.length_cons,List.length_nil,Nat.mul_one] at a
  simp only [view,entry,span,List.length_append]
  rw [show 0::v=[0]++v by rfl,inherit,
    show eastAt [0] m=eastAt [] m++family [0] m from inherit [] [0] _,
    show eastAt v m=eastAt [] m++family v m from inherit [] v _]
  simp only [List.length_append]
  omega

variable {t : Tape} {n k m : Nat}

theorem Ready.later (g : Ready t n) (l : k+m≤n) :
    Ready (below t (train k)) m := by
  have q := g.prefix l
  have f := g.prefix (show k≤n by omega)
  rw [Ready,train,link,rep.add,rep.add,Action.extend] at q
  rw [Ready,train,link] at f
  rw [f] at q
  exact List.append_cancel_left q

def onwards (x : Word) (s : Nat) : Nat → Nat
  | 0 => s
  | i+1 => onwards x s i+(line source x (onwards x s i)).length

theorem follow (x : Word) (s m : Nat) :
    read x (onwards x s m)=turns (read x s) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [onwards,generation,ih,turns]

theorem restart (y : Word) (s m : Nat) :
    let z := zeros s++y
    line source z s=y ∧ read z (onwards z s m)=turns (scan (phase s) y) m := by
  have h : (scan (phase 0) (zeros s)).ones=[] := by
    rw [←List.append_nil (zeros s),skip]
    rfl
  have e := sweep (w:=zeros s++y) (x:=zeros s) (y:=y) (t:=0) rfl
  rw [h,zeros,copies.length,show [false].length=1 by rfl,Nat.one_mul,Nat.zero_add] at e
  change line source (zeros s++y) s=y++[] at e
  rw [List.append_nil] at e
  refine ⟨e,?_⟩
  rw [follow,read,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
