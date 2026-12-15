import Rule30.QuickIslandsTag

/-! The marked generated symbol comes from an original phase-one
write and its physical address within the source tape is known.
No generation after the first can add another mark. -/
namespace Rule30.Quick.Islands.Tag

variable {w : Tape} {i j k : Nat}

theorem emitted (w : Tape) (i k : Nat) :
    bit (output w i) k=true ↔ i%4=1 ∧ head w i=true ∧ k=0 := by
  by_cases b : k<4
  · unfold output rule
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;>
      split <;> try split <;> try split
    all_goals simp_all [bit]
  have a := unit w i
  rw [bit,List.getElem?_eq_none (by omega)]
  simp [show k≠0 by omega]

theorem records (w : Tape) (j k : Nat) :
    bit (written w j) k=true ↔ ∃ i<j,i%4=1 ∧ head w i=true ∧ k=total w i := by
  induction j with
  | zero => simp [written,bit]
  | succ j ih =>
    constructor
    · intro h
      by_cases b : k<total w j
      · rw [written,bit,List.getElem?_append_left (show k<(written w j).length from b)] at h
        obtain ⟨i,l,a⟩ := ih.mp h
        exact ⟨i,by omega,a⟩
      rw [written,bit,List.getElem?_append_right
          (show (written w j).length≤k from Nat.le_of_not_lt b)] at h
      obtain ⟨m,q,p⟩ := (emitted _ _ _).mp h
      change k-total w j=0 at p
      exact ⟨j,by omega,m,q,by omega⟩
    rintro ⟨i,l,m,q,rfl⟩
    by_cases a : i=j
    · subst i
      rw [written,bit,total,List.getElem?_append_right (Nat.le_refl _)]
      exact (emitted _ _ _).mpr ⟨m,q,Nat.sub_self _⟩
    have b := (growth w (i+1) j (by omega)).1
    rw [count,(send _ _).mpr ⟨m,q⟩] at b
    change total w i+4≤total w j at b
    have c : total w i<(written w j).length := by change total w i<total w j;omega
    rw [written,bit,List.getElem?_append_left c]
    exact ih.mpr ⟨i,by omega,m,q,rfl⟩

theorem parity (l : w.length≤j) (q : head w j=true) : j%2=w.length%2 := by
  rw [generated l,records] at q
  obtain ⟨i,_,_,_,b⟩ := q
  have := even w i
  omega

def Direct (w : Tape) (i : Nat) := i<w.length ∧ i%4=2 ∧ bit w i=true
def Later (w : Tape) (i : Nat) :=
  i<w.length ∧ i%4=1 ∧ bit w i=true ∧ (w.length+total w i)%4=2

theorem Later.data (h : Later w i) :
    w.length%2=0 ∧ output w i=[true,false,false,false] ∧
    total w (i+1)=total w i+4 := by
  obtain ⟨a,b,c,d⟩ := h
  have e := (send _ _).mpr ⟨b,(original a).trans c⟩
  have := even w i
  exact ⟨by omega,e,by rw [count,e];rfl⟩

theorem marked (w : Tape) (j : Nat) :
    target.marked (config w j) ↔
      Direct w j ∨ ∃ i,Later w i ∧ j=w.length+total w i := by
  rw [mark_iff]
  constructor
  · rintro ⟨m,q⟩
    by_cases a : j<w.length
    · exact .inl ⟨a,m,(original a).symm.trans q⟩
    have b := parity (by omega : w.length≤j) q
    rw [generated (by omega),records] at q
    obtain ⟨i,_,u,v,o⟩ := q
    have c : i<w.length := by
      by_cases d : i<w.length
      · exact d
      have := parity (by omega : w.length≤i) v
      omega
    exact .inr ⟨i,⟨c,u,(original c).symm.trans v,by omega⟩,by omega⟩
  rintro (⟨l,m,g⟩|⟨i,h,rfl⟩)
  · exact ⟨m,(original l).trans g⟩
  obtain ⟨l,m,g,e⟩ := h
  refine ⟨e,?_⟩
  rw [generated (by omega),records]
  exact ⟨i,by omega,m,(original l).trans g,by omega⟩

end Rule30.Quick.Islands.Tag
