import Rule30.QuickLibrarySealInput

/-!
A separate causal comparison changes just one of the two raw records
at any write. Every future XOR sees the change, and so does the next
load on the same ray. The ordinary programs make no such changes.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

def target (r : Int) (a : Bool) := if a then r-2 else r-1

def edit (x : Row) (i : Int) : Row := fun j => if j=i then !x j else x j

def alter (a : Bool) (d : Bits) : Bits := (d.1,d.2.1 ^^ (!a),d.2.2 ^^ a)

theorem edit_exact (x : Row) (i j : Int) : edit x i j≠x j ↔ j=i := by
  by_cases h : j=i <;> simp [edit,h]

theorem changed (x : Row) (r : Int) (a : Bool) :
    read (edit x (target r a)) r=alter a (read x r) := by
  cases a <;> simp [read,edit,target,alter,show r≠r-1 by omega,show r≠r-2 by omega,
    show r-1≠r-2 by omega,show r-2≠r-1 by omega]

theorem chosen (x : Row) (r : Int) (a : Bool) : x (target r a)=choose a (read x r) := by
  cases a <;> rfl

variable {x y z : Row} {r : Int} {m n t : Nat} {a : Bool} {s : Keys}

theorem lift (h : Upper r y (moving x t)) :
    ∃ z, Upper r z x ∧ ∀ k, read (moving y k) r=read (moving z (t+k)) r := by
  let z := put x r (prepare x r t (read y r)) x
  have high : Upper r z x := putUpper _ _ _ _
  have equal : read (moving z t) r=read y r := prepared high _ _ (putRead _ _ _ _)
  have same : Upper (r-3) y (moving z t) := by
    intro i gt
    by_cases e : i>r
    · exact (h _ e).trans (above high _ _ e).symm
    simp only [read,Prod.mk.injEq] at equal
    rcases show i=r ∨ i=r-1 ∨ i=r-2 by omega with g|g|g
    · exact g.symm ▸ equal.1.symm
    · exact g.symm ▸ equal.2.1.symm
    exact g.symm ▸ equal.2.2.symm
  refine ⟨z,high,fun k => ?_⟩
  rw [moving_add,read,read,above same _ _ (by omega),above same _ _ (by omega),above same _ _ (by omega)]

private theorem pass (q : Mode) (a : Bool) (u v : Bits) (h : flip v=alter a (flip u)) :
    v=alter a u ∧ flip (q.commit v)=alter a (flip (q.commit u)) := by
  rcases u with ⟨c,d,e⟩
  rcases v with ⟨f,g,p⟩
  cases q <;> decide +revert +kernel

theorem Acts.forever (p : Acts y r n t s true) (q : Acts z r n t s true)
    (h : written z r n t s m=alter a (written y r n t s m)) (j : Nat) :
    let u := m+j
    written z r n t s u=alter a (written y r n t s u) ∧
    load z r n t s u=alter a (load y r n t s u) ∧
    (mixed z r n t s u).2.2=(!(mixed y r n t s u).2.2) := by
  have e (i : Nat) : written z r n t s (m+i)=alter a (written y r n t s (m+i)) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [q.store,p.store] at ih
      rw [Nat.add_succ,q.store,p.store,q.reload,p.reload,if_pos rfl,if_pos rfl]
      exact (pass _ _ _ _ ih).2
  have b (u : Bits) : (mix (alter a u)).2.2=(!(mix u).2.2) := by
    rcases u with ⟨d,f,g⟩; cases a <;> cases d <;> cases f <;> cases g <;> rfl
  have c := e j
  rw [q.store,p.store] at c
  dsimp only
  exact ⟨e j,(pass (mode s) a _ _ c).1,by rw [p.use,q.use,e,b]⟩

def writeTime (n t : Nat) (s : Keys) (m : Nat) := start n t m+(times s).write

theorem Station.intervention (g : Station x r n t s) (h : Upper r y x) (m : Nat) :
    let k := writeTime n t s m
    let a := address y r n t s m
    let v := edit (moving y k) (target r a)
    moving v (periodAt n+(times s).load-(times s).write) (target r a)=(!result y r n t s m) ∧
    ∀ j, read (moving v (j*periodAt n)) r=alter a (written y r n t s (m+j)) ∧
      moving v (j*periodAt n+(times s).xor-(times s).write) (r-2)=
        (!(mixed y r n t s (m+j)).2.2) := by
  intro k a v
  have high : Upper r v (moving y k) := by
    intro i gt
    rw [show v=edit (moving y k) (target r a) by rfl,edit,if_neg]
    unfold target; split <;> omega
  obtain ⟨z,upper,agree⟩ := lift high
  have h₁ : Upper r z x := fun i hi => (upper i hi).trans (h i hi)
  have p := g.active h
  have q := g.active h₁
  have diff : written z r n t s m=alter a (written y r n t s m) := by
    simpa only [moving_zero,Nat.add_zero,v,changed] using (agree 0).symm
  have f := p.forever q diff
  have less := order s
  have cap := spacing g
  constructor
  · rw [chosen (moving v (periodAt n+(times s).load-(times s).write)) r a,agree,show k+(periodAt n+(times s).load-(times s).write)=
      start n t (m+1)+(times s).load by unfold k writeTime start; rw [Nat.succ_mul]; omega]
    change choose a (load z r n t s (m+1))=_
    have swap (a : Bool) (w : Bits) : choose a (alter a w)=(!choose a w) := by
      rcases w with ⟨c,d,e⟩; cases a <;> cases c <;> cases d <;> cases e <;> rfl
    rw [(f 1).2.1,swap,(p.reuse m).2.1]
  intro j
  have b := f j
  constructor
  · rw [agree,show k+j*periodAt n=writeTime n t s (m+j) by
      unfold k writeTime start; rw [Nat.add_mul]; omega]
    exact b.1
  change (read (moving v (j*periodAt n+(times s).xor-(times s).write)) r).2.2=_
  rw [agree,show k+(j*periodAt n+(times s).xor-(times s).write)=
    start n t (m+j)+(times s).xor by unfold k writeTime start; rw [Nat.add_mul]; omega]
  exact b.2.2

end Rule30.Quick.Seven.Library.Seal
