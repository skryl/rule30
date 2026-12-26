import Rule30.SuccinctTernarySeed
import Rule30.SuccinctCode

/-!
The header and both infinite backgrounds are fixed. The finite input
is just three concatenated compact codes. The same row works for all
prefixes. Two additional zero records suffice to finish every carry.
-/
namespace Rule30.Succinct.Ternary
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500
attribute [local irreducible] Rule30.run

def encode (u v w : Word) := u.code++(v.code++w.code)

def machine : Loader where
  left := wall
  right := blank
  compile z :=
    match Word.parse z.length z with
    | none => ⟨0,.lit []⟩
    | some (u,r) =>
      match Word.parse r.length r with
      | none => ⟨0,.lit []⟩
      | some (v,t) =>
        match Word.parse t.length t with
        | none => ⟨0,.lit []⟩
        | some (w,_) => seed u v w

theorem cost (u v w : Word) :
    (encode u v w).length=u.code.length+v.code.length+w.code.length := by
  simp [encode,Nat.add_assoc]

theorem installedRow (u v w : Word) :
    machine.explicit.row (encode u v w)=start (streams u v w) := by
  have e : Word.parse w.code.length w.code=some (w,[]) := by
    simpa using Word.parse_ok w [] w.code.length (Nat.le_refl _)
  rw [←Loader.equal,Loader.install]
  simp only [machine,encode,Word.parse_ok u (v.code++w.code)
    (u.code++(v.code++w.code)).length (by simp),
    Word.parse_ok v w.code (v.code++w.code).length (by simp),e]
  exact exactRow _ _ _

def row (u v w : Word) := machine.explicit.row (encode u v w)

def result (u v w : Word) (j : Nat) :=
  Rule30.run (row u v w) (63061+122544*j) (-26126-50738*↑j)

theorem stream (u v w : Word) (j : Nat) :
    let x := row u v w
    let c := incoming (streams u v w) j
    Rule30.run x (12+122544*j) (-23-50738*↑j)=decide (c=0) ∧
    Rule30.run x (13+122544*j) (-22-50738*↑j)=decide (c=2) ∧
    Rule30.run x (14+122544*j) (-21-50738*↑j)=decide (c=1) ∧
    (result u v w j).toNat+2*(incoming (streams u v w) (j+1)).val=
      c.val+(u.bit j).toNat+(v.bit j).toNat+(w.bit j).toNat := by
  obtain ⟨a,b,d⟩ := trit (streams u v w) j
  dsimp only [result,row]
  rw [installedRow,sum]
  exact ⟨a,b,d,(transition _ _).2.2⟩

theorem prefixSum (u v w : Word) (n : Nat) :
    amount (result u v w) n+2^n*(incoming (streams u v w) n).val=
      amount u.bit n+amount v.bit n+amount w.bit n := by
  have h : result u v w=readSum (streams u v w) := by
    funext j
    rw [result,row,installedRow,readSum]
  rw [h]
  exact arithmetic _ _

theorem doneAfter (u v w : Word) (n : Nat) (l : count u v w≤n) :
    incoming (streams u v w) (n+2)=0 := by
  rw [incoming,incoming,outside _ _ _ (n+1) (by omega),outside _ _ _ n l]
  exact (show ∀c : Fin 3,out (out c (triple false false false))
    (triple false false false)=0 by decide +kernel) _

theorem padded (u : Word) (n : Nat) (l : u.width≤n) :
    amount u.bit n=amount u.bit u.width := by
  induction n with
  | zero => rw [show u.width=0 by omega]
  | succ n ih =>
    by_cases h : u.width≤n
    · rw [amount,ih h,Word.outside _ _ h]
      simp
    rw [show u.width=n+1 by omega]

theorem finish {s n a b d : Nat} {q : Fin 3}
    (h : s+2^n*q.val=a+b+d) (e : q=0) : s=a+b+d := by
  subst q
  simpa using h

theorem complete (u v w : Word) :
    amount (result u v w) (count u v w+2)=
      amount u.bit u.width+amount v.bit v.width+amount w.bit w.width := by
  have a := prefixSum u v w (count u v w+2)
  have b := finish a (doneAfter _ _ _ _ (Nat.le_refl _))
  have i := padded u (count u v w+2) (by unfold count;omega)
  have j := padded v (count u v w+2) (by unfold count;omega)
  have k := padded w (count u v w+2) (by unfold count;omega)
  have pair {a b c d : Nat} (e : a=b) (f : c=d) : a+c=b+d := by rw [e,f]
  exact b.trans (pair (pair i j) k)

end Rule30.Succinct.Ternary
