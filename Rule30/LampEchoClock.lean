import Rule30.LampEchoData

/-!
Finite checks of the receiver clock on separate comparison runs.
Only the indicated positive site is replaced. Safety at each low
tick gives equality of the whole unbounded row after the comparison.
-/
namespace Rule30.Quick.LampEcho

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def set (u : Row) (j : Int) (v : Bool) : Row := fun i => if i=j then v else u i

def changeBit (x k : Nat) (v : Bool) :=
  if x.testBit k=v then x else x ^^^ (2^k)

theorem changed (x k : Nat) (v : Bool) (i : Nat) :
    (changeBit x k v).testBit i=if i=k then v else x.testBit i := by
  by_cases h : i=k
  · subst i
    rw [if_pos rfl,changeBit]
    split
    · assumption
    next e =>
      rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl]
      cases p : x.testBit k <;> cases v <;> simp_all
  rw [if_neg h,changeBit]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]

theorem setSite (u : Row) (j : Int) : set u j (u j)=u := by
  funext i
  simp only [set]
  split
  · next h => rw [h]
  rfl

theorem replace (d x k : Nat) (v : Bool) :
    set (state d x) (1+↑k) v=state d (changeBit x k v) := by
  funext j
  by_cases l : j≤0
  · rw [set,if_neg (by omega),left _ _ l,left _ _ l]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [set,right,right,changed]
  split <;> split <;> first | rfl | omega

def cycle (d : Nat) : Decade.Schedule := fun j => (Quick.clock (d+j),false)
def phase (d x t : Nat) := Decade.word x (cycle d) t

abbrev Clean (d x t : Nat) :=
  ∀ i : Fin t, (d+i.val)%8=7 → (phase d x i.val).testBit 0=false

variable {d x y k t : Nat}

theorem motion (h : Clean d x t) :
    run (state d x) t=state (d+t) (phase d x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (fun i l => h ⟨i.val,by omega⟩ l),one _ _ (h ⟨t,by omega⟩)]
    rfl

theorem cleanOf (p : Agree x y k) (l : t≤k) (h : Clean d y t) : Clean d x t := by
  intro i r
  have v : Agree (phase d x i.val) (phase d y i.val) 1 :=
    Decade.agree (cycle d) (p.smaller (by omega))
  rw [v _ (by decide)]
  exact h i r

theorem changeOf (p : Agree x y k) (i : Nat) (v : Bool) :
    Agree (changeBit x i v) (changeBit y i v) k := by
  intro j l
  rw [changed,changed,p j l]

theorem approach (d : Nat) (p : Agree x y k) (l : r+t≤k) :
    Agree (phase d x t) (phase d y t) r :=
  Decade.agree _ (p.smaller l)

end Rule30.Quick.LampEcho
