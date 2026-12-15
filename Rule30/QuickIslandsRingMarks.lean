import Rule30.QuickIslandsRingCycle

/-! Classify every marked command on every binary tape.
At either nonzero length residue modulo three, the first
generation and all its descendants miss the marked phase. -/
namespace Rule30.Quick.Islands.Ring.Tag

private theorem avoid (p k i j : Nat) (a : p%3≠0) (b : i%3=0)
    (u : (p+k)%6=5) (h : k=i+lead j+2) : False := by
  unfold lead at h;split at h <;> omega

theorem off (p q : Nat) (w : Tape) (k : Nat) (a : p%3≠0) :
    ¬target.marked (go (cfg p (generated q w)) k) := by
  induction k using Nat.strongRecOn generalizing p q w
  rename_i k ih
  by_cases z : generated q w=[]
  · rw [z,empty]
    intro h
    have := h.2
    contradiction
  have m : 0<(generated q w).length := List.length_pos_iff.mpr z
  by_cases l : k<(generated q w).length
  · have h := check p (generated q w) [] k l
    rw [List.append_nil,positions] at h
    intro g
    obtain ⟨u,i,e,f,r⟩ := h.mp g
    exact avoid _ _ _ _ a (length_mod q (w.take i)) u r
  let y := generated q w
  have h := drain p y []
  rw [List.append_nil,List.nil_append] at h
  change ¬target.marked (go (cfg p y) k)
  rw [show k=y.length+(k-y.length) by unfold y;omega,add,h]
  exact ih (k-y.length) (by unfold y;omega) (p+y.length) p y (by unfold y; have := length_mod q w;omega)

def Direct (w : Tape) (i : Nat) :=
  i<w.length ∧ i%6=5 ∧ bit w i=true

def Later (w : Tape) (i : Nat) :=
  i<w.length ∧ bit w i=true ∧ w.length%3=0 ∧
    (w.length+prefixSize w i+lead i)%6=3

def Steady (w : Tape) := 0<mass w ∧ final w%6=3

theorem aligned {w : Tape} (h : Steady w) : w.length%3=0 := by
  have := length_mod 0 w
  unfold Steady final payload at h
  omega

theorem last (w : Tape) (k : Nat) :
    target.marked (source w (final w+k)) ↔ Steady w ∧ k%6=2 := by
  by_cases a : w.length%3=0
  · rw [repeating w a,Steady,and_assoc]
  have z := off w.length 0 w ((payload w).length+k) a
  rw [final,Nat.add_assoc,source,add]
  change target.marked (go (source w w.length) _) ↔ _
  rw [write_all]
  exact iff_of_false z (fun h => a (aligned h.1))

theorem middle (w : Tape) (r : Nat) (l : r<(payload w).length) :
    target.marked (source w (w.length+r)) ↔ ∃ i,Later w i ∧ r=address w i := by
  rw [second _ _ l,located]
  constructor
  · rintro ⟨h,i,a,g,rfl⟩
    have := mod3 w i
    unfold address lead at h
    refine ⟨i,⟨a,g,?_,?_⟩,rfl⟩
    · split at h <;> omega
    unfold lead;omega
  rintro ⟨i,⟨a,g,u,h⟩,rfl⟩
  exact ⟨by unfold address;omega,i,a,g,rfl⟩

theorem classified (w : Tape) (j : Nat) :
    target.marked (source w j) ↔
      Direct w j ∨ (∃ i,Later w i ∧ j=w.length+address w i) ∨
      (∃ k,Steady w ∧ k%6=2 ∧ j=final w+k) := by
  constructor
  · intro h
    by_cases b : j<w.length
    · rw [first _ _ b,←bit_iff] at h
      exact .inl ⟨b,h⟩
    by_cases c : j<final w
    · have q := middle w (j-w.length) (by unfold final at c;omega)
      rw [Nat.add_sub_of_le (by omega)] at q
      obtain ⟨i,l,e⟩ := q.mp h
      exact .inr (.inl ⟨i,l,by omega⟩)
    have q := last w (j-final w)
    rw [Nat.add_sub_of_le (by omega)] at q
    exact .inr (.inr ⟨_,(q.mp h).1,(q.mp h).2,by omega⟩)
  rintro (a|⟨i,l,rfl⟩|⟨k,l,g,rfl⟩)
  · rw [first _ _ a.1,←bit_iff]
    exact a.2
  · exact (middle _ _ (inside l.1 l.2.1)).mpr ⟨i,l,rfl⟩
  exact (last _ _).mpr ⟨l,g⟩

end Rule30.Quick.Islands.Ring.Tag
