import Rule30.BobbinLogicBranchTable

/-! Free labels determine every phase action. Equivalently a controller
may prescribe arbitrary feedback at the root and at every prefix whose
last symbol belongs to the set of phases 0 through 3. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act below)
set_option Elab.async false

def labels (w : Tape) : Table := fun p j => jump (below w (p++[j]))

theorem knows (n : Nat) (w : Tape) : Reads n (labels w) w := fun _ _ _ _ => rfl

theorem forceLast {a b : Digit → Digit} (e : sum a=sum b)
    (p : ∀i,i≠4 → a i=b i) : a=b := by
  funext i
  by_cases ne : i≠4
  · exact p i ne
  have z : i=4 := Classical.byContradiction ne
  subst i
  rw [sum,sum,p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide)] at e
  exact (show ∀x y z : Digit,x+y=x+z → y=z by decide) _ _ _ e

theorem determine {w v : Tape} (n : Nat) (a : Match w v) (p : Reads n (labels v) w) :
    Same (n+1) w v := by
  induction n generalizing w v with
  | zero =>
    intro s l
    obtain ⟨t,i,rfl,r⟩ := Action.split l
    rw [List.eq_nil_of_length_eq_zero r,List.nil_append]
    change [(send i w).write]=[(send i v).write]
    rw [Affine.endAt,Affine.endAt]
    change [i+jump w]=[i+jump v]
    rw [a.1]
  | succ n ih =>
    have f : shifts (sec w)=shifts (sec v) := forceLast
      (by rw [total,total,a.2]) (p [] (Nat.succ_pos _))
    have g (j : Digit) : Match (sec w j) (sec v j) :=
      ⟨congrFun f j,by rw [necessary _ _,necessary _ _,f]⟩
    have e (j : Digit) : Reads n (labels (sec v j)) (sec w j) :=
      fun s l k ne => p (j::s) (Nat.succ_lt_succ l) k ne
    intro s l
    match s with
    | [] => contradiction
    | j::s =>
      rw [act,act,Affine.endAt,Affine.endAt]
      change (j+jump w)::act (sec w j) s=(j+jump v)::act (sec v j) s
      rw [a.1,ih (g j) (e j) _ (Nat.succ.inj l)]

theorem same_iff (n : Nat) (w v : Tape) :
    Same (n+2) w v ↔ Match w v ∧ Reads (n+1) (labels v) w := by
  constructor
  · intro h
    exact ⟨h.matchEq,fun p l j _ => h.label (p++[j]) (by simp;omega)⟩
  rintro ⟨a,b⟩
  exact determine _ a b

def Allows (n : Nat) (p : Tape) :=
  p=[] ∨ ∃q : Tape,∃j : Digit,q.length<n ∧ j≠4 ∧ p=q++[j]

/-- No restrictions on how a prescribed increment depends on the
earlier cursors. All allowed prefixes work on the same literal word. -/
theorem feedback (n : Nat) (f : Tape → Digit) (m : Digit) :
    ∃w,weight w=m ∧ ∀p,Allows n p → ∀i,act w (p++[i])=act w p++[i+f p] := by
  obtain ⟨w,a,b,e⟩ := table n (f []) m (fun p j => f (p++[j]))
  refine ⟨w,b,?_⟩
  intro p l i
  have d : jump (below w p)=f p := by
    rcases l with rfl|⟨q,j,t,h,rfl⟩
    · exact a
    · exact e _ t _ h
  rw [Action.last,Action.shift,Affine.endAt]
  change act w p++[i+(0+jump (below w p))]=_
  rw [d,(show ∀x : Digit,0+x=x by decide)]

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
