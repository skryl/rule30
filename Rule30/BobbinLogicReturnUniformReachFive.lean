import Rule30.BobbinLogicReturnUniformReachPath

/-!
At nonzero root shift the five residues of the count take all five
possible exits. The quotient copies each contain a 4, hence retain
a productive descendant at every entering phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Action (rep)
open Energy (mass)
open Branch (sec jump)
set_option Elab.async false

def initial (l w : Tape) (r : Digit) := l++rep w r.val

def key (p : Digit) (l w : Tape) (r : Digit) := phaseAt p (initial l w r)

def decodeKey (p : Digit) (l w : Tape) (i : Digit) :=
  (i-phaseAt p l)*jump w*jump w*jump w

def group (w : Tape) (i : Digit) := sec (rep w 5) i

variable {w l c : Tape} {p : Digit}

theorem key_eq (p : Digit) (l w : Tape) (r : Digit) :
    key p l w r = phaseAt p l + r * jump w := by
  rw [key,initial,phaseAt,Branch.joinJump,add,
      show ∀r : Digit, phase r.val=r by decide,phaseAt]
  exact (show ∀ a b c : Digit,a+(b+c)=a+b+c by decide) _ _ _

theorem invert (z : jump w≠0) (r : Digit) : decodeKey p l w (key p l w r) = r := by
  rw [decodeKey,key_eq]
  exact (show ∀ a r d : Digit,d≠0 → (a+r*d-a)*d*d*d=r by decide) _ _ _ z

theorem all (z : jump w≠0) (i : Digit) : key p l w (decodeKey p l w i) = i := by
  rw [key_eq,decodeKey]
  exact (show ∀ a i d : Digit,d≠0 → a+(i-a)*d*d*d*d=i by decide) _ _ _ z

theorem has4 (a : 0<mass w) (z : jump w≠0) (i : Digit) :
    ∃ u v, group w i = u++[4]++v := by
  obtain ⟨j,b,g⟩ := Energy.front _ a
  let r := decodeKey i [] w j
  have e : phaseAt i (rep w r.val)=j := all z j (p:=i) (l:=[])
  have m : 5=r.val+(1+(4-r.val)) := by omega
  rw [group,congrArg (rep w) m,rep.add,rep.add,show rep w 1=w by simp [rep],sections,e,sections,g]
  exact ⟨sec (rep w r.val) i,b++sec (rep w (4-r.val)) (phaseAt j w),by simp [List.append_assoc]⟩

theorem healthy (a : 0<mass w) (z : jump w≠0) (i j : Digit) :
    0<mass (group w i) ∧ 0<mass (sec (group w i) j) := by
  obtain ⟨u,v,e⟩ := has4 a z i
  have t : 0 < mass (sec [4] (phaseAt j u)) :=
    (show ∀ x : Digit, 0 < mass (sec [4] x) by decide) _
  rw [e,sections,sections]
  simp only [Energy.mass.join]
  have t' : 0 < mass [4] := by decide
  omega

theorem split (r : Digit) (a : Nat) :
    turn (setup p l w c (r.val+5*a)) =
      setup (key p l w r+jump c) (sec (initial l w r) p)
        (group w (key p l w r)) (sec c (key p l w r)) a := by
  have z : jump (rep w 5)=0 := by
    rw [add];exact (show ∀ x : Digit, phase 5*x=0 by decide) _
  rw [setup,rep.add,← List.append_assoc l,rep.mul]
  exact silent (l:=initial l w r) z a

theorem count (a : Nat) : (phase a).val + 5*(a/5) = a := Nat.mod_add_div a 5

theorem coordinate (a : Nat) :
    (turn (setup p l w c a)).write = key p l w (phase a)+jump c := by
  have z := split (p := p) (l := l) (w := w) (c := c) (phase a) (a/5)
  rw [count] at z
  rw [z]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
