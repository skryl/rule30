import Rule30.BobbinLogicBranchPair

/-! Independent cursor increments at every nonempty address ending
in 0, 1, 2 or 3. The increments at addresses ending in 4 follow from
the mass at the parent. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act below)
set_option Elab.async false

abbrev Table := Tape → Digit → Digit

def Reads (n : Nat) (f : Table) (w : Tape) :=
  ∀p : Tape, p.length<n → ∀j : Digit,j≠4 → jump (below w (p++[j]))=f p j

def complete (m : Digit) (f : Digit → Digit) (j : Digit) :=
  if j=4 then m-(f 0+f 1+f 2+f 3) else f j

theorem complete.sum (m : Digit) (f : Digit → Digit) : Branch.sum (complete m f)=m := by
  change f 0+f 1+f 2+f 3+(m-(f 0+f 1+f 2+f 3))=m
  exact (show ∀x y : Digit,x+(y-x)=y by decide) _ _

theorem Same.smaller {u v : Tape} {n m : Nat} (h : Same n u v) (l : m≤n) : Same m u v := by
  intro s d
  have e := h (s++List.replicate (n-m) 0) (by rw [List.length_append,List.length_replicate,d];omega)
  rw [Action.extend,Action.extend] at e
  exact List.append_inj_left e ((Action.length ..).trans (Action.length ..).symm)

theorem Same.label {u v : Tape} {n : Nat} (h : Same n u v) (s : Tape) (l : s.length<n) :
    jump (below u s)=jump (below v s) := by
  apply Same.jumpEq (n:=0)
  intro w d
  have e := h.smaller (m:=(s++w).length) (by rw [List.length_append,d];omega) _ rfl
  rw [Action.extend,Action.extend,h.smaller (Nat.le_of_lt l) s rfl] at e
  exact List.append_cancel_left e

theorem Programs.child {w : Tape} {s : Digit} {g : Digit → Tape} {n : Nat}
    (p : Programs n s g w) (j : Digit) : Same n (sec w j) (g j) := by
  intro t l
  have e := p j t l
  rw [act] at e
  exact (List.cons.inj e).2

theorem Programs.root {w : Tape} {s : Digit} {g : Digit → Tape} {n : Nat}
    (p : Programs n s g w) : jump w=s := by
  have a := p 0 (List.replicate n 0) (List.length_replicate ..)
  rw [act,Affine.endAt] at a
  exact (show ∀x y : Digit,0+x=0+y → x=y by decide) _ _ (List.cons.inj a).1

/-- Choose all the free labels independently, including at the root.
One FIFO word realizes the entire finite table. -/
theorem table (n : Nat) (d m : Digit) (f : Table) :
    ∃w,jump w=d ∧ weight w=m ∧ Reads n f w := by
  induction n generalizing d m f with
  | zero =>
    exact ⟨standard d m,(standard.spec d m).1,(standard.spec d m).2,
      fun _ l => False.elim (by omega)⟩
  | succ n ih =>
    let a := complete m (f [])
    let b (j : Digit) := m+a (j-1)-a j
    let g (j : Digit) := ih (a j) (b j) (fun t => f (j::t))
    let u (j : Digit) := (g j).choose
    have spec (j : Digit) :
        jump (u j)=a j ∧ weight (u j)=b j ∧ Reads n (fun t => f (j::t)) (u j) :=
      (g j).choose_spec
    have e : shifts u=a := funext (fun j => (spec j).1)
    have l : sum a=m := complete.sum _ _
    have c : Compatible u := by
      intro j
      rw [e,l]
      exact (spec j).2.1
    obtain ⟨w,z⟩ := compile (n+2) d u c
    have k : shifts (sec w)=a :=
      funext (fun j => ((z.child j).jumpEq).trans (spec j).1)
    refine ⟨w,z.root,by rw [←total,k,l],?_⟩
    intro p lp j ne
    match p with
    | [] =>
      change shifts (sec w) j=_
      rw [k]
      exact if_neg ne
    | i::p =>
      have t := Nat.lt_of_succ_lt_succ lp
      change jump (below (sec w i) (p++[j]))=_
      rw [(z.child i).label _ (by rw [List.length_append];simp;omega)]
      exact (spec i).2.2 _ t j ne

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
