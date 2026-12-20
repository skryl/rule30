import Rule30.ComplexitySweep

/-!
After testing zero on just one incoming label, a fixed length block
of actual signed-update instructions performs a whole lookup.
One input pin per vertex is sufficient. No branching on the count
is used in the block itself.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option Elab.async false

variable {α : Type} {n : Nat}
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Trio.Logic.Store.Flow

variable (v : α → Bool)

def input : Option α → Bool
  | some a => v a
  | none => false

def plus (b : Bool) : Inst (Option α) :=
  ⟨⟨fun p => if p.1 && b then 2 else 1,Prod.fst⟩,none⟩

def pick (a : Branch α n) : Inst (Option α) :=
  ⟨⟨fun _ => 1,fun p => p.1 && (if a.low.val≤a.high.val then p.2 else !p.2)⟩,some a.key⟩

def debit : Inst (Option α) :=
  ⟨⟨fun _ => 0,fun _ => false⟩,none⟩

def repeatPlus (b : Bool) (d : Nat) := List.replicate d (plus (α:=α) b)

def base (a : Slot α n) := a.after.val+1+min a.low.val a.high.val
def gap (a : Slot α n) := max a.low.val a.high.val-min a.low.val a.high.val

def code (a : Slot α n) : Program (Option α) :=
  repeatPlus true (base a)++(pick a.toBranch::(repeatPlus true (gap a)++
    (repeatPlus false (2*n-base a-gap a)++[debit])))

theorem total (a : Slot α n) : (code a).length=2*n+2 := by
  simp only [code,repeatPlus,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,base,gap]
  omega

private def laws (p : Program (Option α)) (q r : State) :=
  legal (input v) p q ∧ result (input v) p q=r

private theorem many (b h : Bool) (d i : Nat) :
    laws v (repeatPlus b d) ⟨i,h⟩ ⟨i+(if h && b then d else 0),h⟩ := by
  induction d generalizing i with
  | zero => simp [laws,repeatPlus,List.replicate,legal,result]
  | succ d ih =>
    have e : (State.mk i h).next (plus b) (input v)=⟨i+(if h && b then 1 else 0),h⟩ := by
      cases h <;> cases b <;> simp [State.next,plus,Op.update]
    rw [laws,repeatPlus,List.replicate_succ,legal,result,e]
    have u := ih (i+(if h && b then 1 else 0))
    refine ⟨⟨?_,u.1⟩,?_⟩
    · cases h <;> cases b <;> simp [State.valid,plus,Op.allowed]
    change result (input v) (repeatPlus b d) _=_
    rw [u.2]
    split <;> simp_all <;> omega

private theorem together {p r : Program (Option α)} {q x y : State}
    (u : laws v p q x) (t : laws v r x y) : laws v (p++r) q y := by
  induction p generalizing q with
  | nil => rw [←u.2] at t;exact t
  | cons a p ih =>
    have s := ih (q:=q.next a (input v)) ⟨u.1.2,u.2⟩
    exact ⟨⟨u.1.1,s.1⟩,s.2⟩

def choose (a : Branch α n) (h : Bool) :=
  h && (if a.low.val≤a.high.val then v a.key else !v a.key)

private theorem query (a : Branch α n) (i : Nat) (h : Bool) :
    laws v [pick a] ⟨i,h⟩ ⟨i,choose v a h⟩ := by
  simp [laws,legal,result,State.valid,Op.allowed,State.next,Op.update,pick,input,choose]

private theorem last (i : Nat) (h : Bool) (l : 1≤i) :
    laws v [debit] ⟨i,h⟩ ⟨i-1,false⟩ := by
  simp [laws,legal,result,State.valid,Op.allowed,State.next,Op.update,debit,l]

private theorem arithmetic (a : Slot α n) (i : Nat) :
    i+(if decide (i=0) && true then base a else 0)+
      (if choose v a.toBranch (decide (i=0)) && true then gap a else 0)
    = count v a i+1 := by
  by_cases z : i=0
  · cases e : v a.key <;> by_cases l : a.low.val≤a.high.val <;>
      simp [count,z,target,choose,base,gap,e,l] <;> omega
  simp [count,z,choose]
  omega

theorem lookup (a : Slot α n) (i : Nat) :
    legal (input v) (code a) ⟨i,decide (i=0)⟩ ∧
    result (input v) (code a) ⟨i,decide (i=0)⟩=⟨count v a i,false⟩ := by
  have part := together v (many v true (decide (i=0)) (base a) i)
    (together v (query v a.toBranch _ _)
      (together v (many v true _ (gap a) _)
        (many v false _ (2*n-base a-gap a) _)))
  rw [arithmetic] at part
  simp only [Bool.and_false,Bool.false_eq_true,if_false,Nat.add_zero] at part
  have r := together v part (last v _ _ (Nat.le_add_left 1 _))
  simp only [List.append_assoc,List.cons_append,List.nil_append,Nat.add_sub_cancel] at r
  exact r

theorem key (a : Slot α n) :
    ((code a).map Inst.key).filterMap id=[a.key] := by
  simp [code,repeatPlus,plus,debit,pick,List.filterMap_replicate]

/-! The same instructions can add either of two chosen amounts at
an externally specified flag and subtract a nonzero common debit. -/
namespace Trim

def gap (a : Branch α n) := max a.low.val a.high.val - min a.low.val a.high.val

def code (a : Branch α (n+1)) (d : Nat) : Program (Option α) :=
  repeatPlus true (min a.low.val a.high.val) ++
    (pick a :: (repeatPlus true (gap a) ++
      (repeatPlus false (n-max a.low.val a.high.val) ++
        (List.replicate d debit ++ repeatPlus false (n-d)))))

theorem total (a : Branch α (n+1)) (d : Nat) (hd : d≤n) :
    (code a d).length=2*n+1 := by
  simp only [code,repeatPlus,List.length_append,List.length_cons,List.length_replicate,gap]
  have := a.low.isLt
  have := a.high.isLt
  omega

theorem key (a : Branch α (n+1)) (d : Nat) :
    ((code a d).map Inst.key).filterMap id=[a.key] := by
  simp [code,repeatPlus,plus,debit,pick,List.filterMap_replicate]

private theorem charge (d i : Nat) (h : Bool) (l : 0<d) :
    laws v (List.replicate d debit) ⟨i+d,h⟩ ⟨i,false⟩ := by
  induction d generalizing h with
  | zero => contradiction
  | succ d ih =>
    have r := last v (i+d.succ) h (by omega)
    rw [show i+d.succ-1=i+d by omega] at r
    rw [List.replicate_succ]
    by_cases z : d=0
    · subst d
      exact r
    exact together v r (ih false (by omega))

theorem correct (a : Branch α (n+1)) (d i j : Nat) (h : Bool)
    (l : 0<d) (e : i+(if h then (target v a).val else 0)=j+d) :
    legal (input v) (code a d) ⟨i,h⟩ ∧
    result (input v) (code a d) ⟨i,h⟩=⟨j,false⟩ := by
  have part := together v (many v true h (min a.low.val a.high.val) i)
    (together v (query v a _ _)
      (together v (many v true _ (gap a) _)
        (many v false _ (n-max a.low.val a.high.val) _)))
  have add : i+(if h && true then min a.low.val a.high.val else 0)+
      (if choose v a h && true then gap a else 0) = j+d := by
    cases h <;> cases b : v a.key <;> by_cases q : a.low.val≤a.high.val <;>
      simp [target,choose,gap,b,q] at e ⊢ <;> omega
  rw [add] at part
  simp only [Bool.and_false,Bool.false_eq_true,if_false,Nat.add_zero] at part
  have r := together v part (together v (charge v d j _ l) (many v false false (n-d) _))
  simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.and_false,
    Bool.false_eq_true,if_false,Nat.add_zero] at r
  exact r

end Trim

end Rule30.Complexity.Sweep
