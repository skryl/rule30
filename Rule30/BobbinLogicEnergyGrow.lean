import Rule30.BobbinLogicEnergyCone

/-! A prescribed prefix of leading 4s can grow exponentially. Applied
to an arbitrary controller, this bounds the length of a flat interval
in the five-branch mass argument. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below rep)
open Branch (sec)
open Scale (route unary)
set_option Elab.async false

def pump (k : Nat) := rep (route .push) k

theorem pump.length (k : Nat) : (pump k).length=36*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pump,rep,←pump,List.length_append,show (route .push).length=36 by rfl,ih,Nat.mul_succ]
    omega

theorem pump.leading (k m : Nat) : below (unary m) (pump k)=unary (5^k*m) := by
  induction k generalizing m with
  | zero => rw [Nat.pow_zero,Nat.one_mul];rfl
  | succ k ih =>
    have a := (Scale.many .push m).2
    change below (unary (1*m)) (route .push)=unary (5*m) at a
    rw [Nat.one_mul] at a
    rw [pump,rep,←pump,Action.below.append,a,ih,Nat.pow_succ,Nat.mul_assoc]

theorem unarySize (m : Nat) : (unary m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [unary,rep,←unary,List.length_append,List.length_singleton,ih,Nat.add_comm]

theorem front (w : Tape) (h : 0<mass w) : ∃i v,sec w i=[4]++v := by
  induction w with
  | nil => contradiction
  | cons r w ih =>
    by_cases z : r=3
    · subst r
      obtain ⟨q,u,e⟩ := ih (by simpa [mass,put] using h)
      refine ⟨q-1,u,?_⟩
      rw [first,(show ∀x : Digit,next (x-1) 3=x by decide),e]
      rfl
    have a : put (if r=0 then 4 else if r=2 then 3 else 2) r =
        [4]++(if r=4 then [0] else []) :=
      (show ∀d : Digit,d≠3 →
        put (if d=0 then 4 else if d=2 then 3 else 2) d=[4]++(if d=4 then [0] else [])
         by decide) r z
    refine ⟨if r=0 then 4 else if r=2 then 3 else 2,?_⟩
    rw [first,a,List.append_assoc]
    exact ⟨_,rfl⟩

theorem grow (w : Tape) (h : 0<mass w) (k : Nat) :
    ∃i v,below w (i::pump k)=unary (5^k)++v := by
  obtain ⟨i,v,e⟩ := front w h
  refine ⟨i,below v (act [4] (pump k)),?_⟩
  change below (sec w i) (pump k)=_
  rw [e,Action.below.product,show [4]=unary 1 by rfl,pump.leading,Nat.mul_one]

theorem growLength (w : Tape) (h : 0<mass w) (k : Nat) :
    ∃s : Tape,s.length=36*k+1 ∧ 5^k≤(below w s).length := by
  obtain ⟨i,v,e⟩ := grow w h k
  exact ⟨i::pump k,by rw [List.length_cons,pump.length],
      by rw [e,List.length_append,unarySize];omega⟩

theorem flatWindow (w : Tape) (l : Nat)
    (h : ∀s : Tape,s.length≤l → mass w≤mass (below w s)) (s : Tape) (p : s.length≤l) :
    mass (below w s)=mass w := by
  induction s generalizing w l with
  | nil => rfl
  | cons i s ih =>
    have e : ∀j,mass w≤mass (sec w j) := fun j => h [j] (by simp at p ⊢;omega)
    have a := balance w i
    rw [flat e i,flat e (i-1)] at a
    have d := Nat.add_right_cancel a
    have q : ∀t : Tape,t.length≤l-1 → mass (sec w i)≤mass (below (sec w i) t) := by
      intro t r
      rw [d]
      exact h (i::t) (by simp at p ⊢;omega)
    exact (ih _ _ q (by simp at p;omega)).trans d

theorem shrink (w : Tape) (k : Nat) (h : 0<mass w) (b : mass w<5^k) :
    ∃s : Tape,s.length≤36*k ∧ mass (below w s)<mass w := by
  apply Classical.byContradiction
  intro z
  have a (s : Tape) (l : s.length≤36*k) : mass w≤mass (below w s) :=
    Nat.le_of_not_lt (fun d => z ⟨s,l,d⟩)
  obtain ⟨u,e,d⟩ := growLength w h k
  obtain ⟨s,i,rfl,l⟩ := Action.split e
  rw [Action.below.append] at d
  change 5^k≤(sec (below w s) i).length at d
  rw [mass.length,flatWindow w _ a _ (Nat.le_of_eq l)] at d
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
