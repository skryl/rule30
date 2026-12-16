import Rule30.PentaTollPair

/-! Both independent input wires of every two-input gate have
the exact counterfactual effect on the full alarm movie. -/
namespace Rule30.Penta.Toll.Binary.Pair
set_option Elab.async false
variable {f : Logic} {v : Data} {i : Nat} {a : Op} {u w : List Op}

def answer (f : Logic) (v : Data) (i : Nat) (c : Bool) (k : Nat) :=
  if k=i then c else out f v k

theorem response (f : Logic) (v : Data) (i : Nat) (c : Bool) (k : Nat) :
    (if k<i then reg (feed f v) false (k+1) else forward (feed f v) i c (k-i))=
      answer f v i c k := by
  rw [answer]
  by_cases a : k<i
  · rw [if_pos a,if_neg (by omega),actual]
  rw [if_neg a]
  by_cases b : k=i
  · rw [if_pos b,b,Nat.sub_self,forward]
  obtain ⟨j,rfl⟩ : ∃j,k=i+1+j := ⟨k-(i+1),by omega⟩
  rw [if_neg (by omega),show i+1+j-i=j+1 by omega,forward,acted]

theorem changed (g : block (feed f v) i=u++a::w) (c : Bool)
    (e : ∀d,result d u a w=c) (t : Nat) :
    plate.fires (edge (input f v) i u.length t) ↔
      ∃k,t=anchor k ∧ answer f v i c k=true := by
  rw [input,(edited g false t).1,e]
  simp only [response]

theorem left (f : Logic) (v : Data) (i t : Nat) :
    plate.fires (edge (input f v) i 0 t) ↔
      ∃k,t=anchor k ∧ answer f v i (f i (!(v i).1) (v i).2) k=true :=
  changed (f:=f) (v:=v) (i:=i) (u:=[]) (a:=load (v i).1) (w:=((v i).2,f i)::pad)
    rfl (f i (!(v i).1) (v i).2) (fun _ => quiet _) t

theorem right (f : Logic) (v : Data) (i t : Nat) :
    plate.fires (edge (input f v) i 1 t) ↔
      ∃k,t=anchor k ∧ answer f v i (f i (v i).1 (!(v i).2)) k=true :=
  changed (f:=f) (v:=v) (i:=i) (u:=[load (v i).1]) (a:=((v i).2,f i)) (w:=pad)
    rfl (f i (v i).1 (!(v i).2)) (fun _ => quiet _) t

def compare : Logic := fun _ a b => a != b

theorem mismatch (v : Data) (t : Nat) :
    let x := input compare v
    plate.fires (run x t) ↔ ∃k,t=anchor k ∧ (v k).1≠(v k).2 := by
  dsimp only
  rw [sounds]
  simp [out,compare]

theorem either (v : Data) (i t : Nat) (j : Fin 2) :
    let x := input compare v
    plate.fires (edge x i j.val t) ↔ ∃k,t=anchor k ∧
      (if k=i then (v k).1=(v k).2 else (v k).1≠(v k).2) := by
  have a : compare i (!(v i).1) (v i).2=compare i (v i).1 (!(v i).2) := by
    unfold compare
    cases (v i).1 <;> cases (v i).2 <;> decide
  have e : plate.fires (edge (input compare v) i j.val t) ↔
      ∃k,t=anchor k ∧ answer compare v i (compare i (v i).1 (!(v i).2)) k=true := by
    by_cases l : j.val=0
    · rw [l,left,a]
    rw [show j.val=1 by omega,right]
  dsimp only
  rw [e]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  rw [answer]
  split
  · rename_i h
    subst k
    unfold compare
    cases (v i).1 <;> cases (v i).2 <;> decide
  simp [out,compare]

end Rule30.Penta.Toll.Binary.Pair
