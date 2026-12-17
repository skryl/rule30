import Rule30.BobbinLogicBranchCompile

/-! An arbitrary signature-zero correction can be placed below any
chosen branch address, with no change at any other address of the same
length. The corrected word itself has zero signature. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act inv)
set_option Elab.async false

theorem matchValid (n : Nat) : Valid (n+2) Match where
  extendsSame h := h.matchEq
  sym h := ⟨h.1.symm,h.2.symm⟩
  trans h e := ⟨h.1.trans e.1,h.2.trans e.2⟩
  both h e := by
    unfold Match
    rw [joinJump,joinJump,joinWeight,joinWeight,h.1,e.1,h.2,e.2]
    exact ⟨rfl,rfl⟩

theorem matchCommutes : Abelian Match := by
  intro a b
  unfold Match
  have c (x y : Digit) : x+y=y+x := by decide +revert
  rw [joinJump,joinJump,joinWeight,joinWeight,c (jump a),c (weight a)]
  exact ⟨rfl,rfl⟩

def Node (n : Nat) (p c w : Tape) :=
  ∀q t : Tape, q.length=p.length → t.length=n →
    act w (q++t)=q++(if q=p then act c t else t)

/-- The output is local on all words of the requested common depth.
Neither the size of the correction nor the actions at greater depth
are prescribed. -/
theorem node (n : Nat) (p c : Tape) (h : Match c []) :
    ∃w,Match w [] ∧ Node n p c w := by
  induction p with
  | nil =>
    refine ⟨c,h,?_⟩
    intro q t l _
    rw [List.eq_nil_of_length_eq_zero l,if_pos rfl,List.nil_append,List.nil_append]
  | cons i p ih =>
    obtain ⟨u,e,a⟩ := ih
    obtain ⟨w,q,z,f,g⟩ := matchLocal ((matchValid 0).sym e) (p.length+n+2) i
    refine ⟨w,z _ (matchValid _) matchCommutes,?_⟩
    intro r t l d
    match r with
    | [] => contradiction
    | j::r =>
      have b : r.length=p.length := Nat.succ.inj l
      have size : (r++t).length=p.length+n := by rw [List.length_append,b,d]
      rw [List.cons_append,act,q,List.cons_append]
      change j::act (sec w j) (r++t)=_
      by_cases eq : j=i
      · subst j
        rw [List.append_nil] at f
        rw [f.drop.drop _ size,a _ _ b d]
        simp
      rw [(g j eq).drop.drop _ size,Action.none]
      simp [eq]

theorem correctNode (n : Nat) (p u v : Tape) (h : Match u v) :
    ∃c w, Match w [] ∧ Node n p c w ∧ Same n (c++u) v := by
  let c := v++inv (n+2) u
  have m := matchValid n
  have g : Match c [] := m.trans (m.right (m.sym h) _) (m.erase u)
  obtain ⟨w,z,e⟩ := node n p c g
  refine ⟨c,w,z,e,?_⟩
  have k := sameValid (n+2)
  have y : Same (n+2) (c++u) v := by
    simpa only [c,List.append_assoc] using k.trim (k.remove u) v
  exact y.drop.drop

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
