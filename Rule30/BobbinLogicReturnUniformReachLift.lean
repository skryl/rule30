import Rule30.BobbinLogicReturnUniformReach

/-! Prescribing one child places no restriction on the signature of
its parent. Other children may be adjusted to satisfy the sibling law. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Branch (sec jump weight Same)
set_option Elab.async false

theorem prescribed (i m : Digit) (v : Tape) :
    ∃ f, Branch.sum f=m ∧ Branch.Fits f i v := by
  let e := weight v+jump v-m
  let f := Branch.pack (jump v) 0 0 e m
  have z : Branch.Fits f 0 v := by
    refine ⟨rfl,?_⟩
    rw [Branch.load,show f=_ from rfl,Branch.pack.sum]
    change m+e-jump v=weight v
    exact (show ∀x y z : Digit,x+(y+z-x)-z=y by decide) _ _ _
  refine ⟨Branch.roll i f,?_,z.rollBy i (by decide +revert)⟩
  rw [Branch.roll.sum,Branch.pack.sum]

theorem realize (n : Nat) (d m : Digit) (g : Digit → Tape)
    (a : Branch.Compatible g) (h : Branch.sum (Branch.shifts g)=m) :
    ∃ c, jump c=d ∧ weight c=m ∧ ∀ i, Same n (sec c i) (g i) := by
  obtain ⟨c,t⟩ := Branch.compile (n+1) d g a
  have e : Branch.shifts (sec c) = Branch.shifts g :=
    funext (fun i => (t.child i).jumpEq)
  exact ⟨c,t.root,by rw [←Branch.total,e,h],fun i => (t.child i).drop⟩

theorem one (n : Nat) (d m i : Digit) (v : Tape) :
    ∃ c, jump c=d ∧ weight c=m ∧ Same n (sec c i) v := by
  obtain ⟨f,t,u⟩ := prescribed i m v
  have a : Branch.shifts (Branch.fill i i v v f)=f :=
    funext (fun j => (Branch.fill.spec u u j).1.symm)
  obtain ⟨c,z,e,p⟩ := realize n d m _ (Branch.fill.compatible u u) (by rw [a,t])
  exact ⟨c,z,e,by simpa only [Branch.fill,if_pos rfl] using p i⟩

variable {k : Nat} {p : Digit} {l w : Tape}

theorem back (z : jump w=0) (d m : Digit)
    (h : Free k (phaseAt p l+d) (sec l p) (sec w (phaseAt p l))) :
    Fixed k p l w d m := by
  obtain ⟨n,c,g⟩ := h
  obtain ⟨v,e,u,b⟩ := one n d m (phaseAt p l) c
  refine ⟨n+1,v,e,u,?_⟩
  intro a b' r
  have t := r.tail
  have d' : phaseAt (phaseAt p l) v=phaseAt p l+d := congrArg _ e
  rw [silent z,silent z,d'] at t
  exact g.change b a b' t

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
