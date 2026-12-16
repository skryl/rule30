import Rule30.PentaPostBell

/-! On all literal payloads of a given length, one positive result
forces a common early positive result for an entire family with an
arbitrary prefix and the same short suffix. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false
variable {c : CTS.Program} {m d n : Nat} {u v z w : List Bool}

theorem suffix (s : u.length=v.length)
    (l : d<start c (u++z).length+z.length) :
    trace (seed c (u++z)) d=trace (seed c (v++z)) d := by
  have sz : (u++z).length=(v++z).length := by simp [s]
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases a : d<start c (u++z).length
    · exact common sz a
    unfold start at l a
    have same : seed c (u++z) (-↑d)=seed c (v++z) (-↑d) := by
      have le := List.length_append (as:=u) (bs:=z)
      rw [middle c (by omega) (by rw [bounds];omega),
        middle c (by omega) (by rw [bounds];omega)]
      simp only [List.length_append,List.append_assoc] at *
      conv => lhs;rw [List.getElem_append_right (by omega)]
      conv => rhs;rw [List.getElem_append_right (by omega)]
      congr 1 <;> omega
    rw [←word_at (clear c _),←word_at (clear c _),word,word,read,read,
      causal (q':=trace (seed c (v++z))) (fun i h => ih i h (by unfold start;omega)),
      Bool.xor_left_inj] at same
    exact same

theorem Bell.cylinder (b : Bell m) (h : b.sounds c w) (l : m≤w.length) :
    ∃z : List Bool, z.length=m ∧ ∃d,start c w.length+m>d ∧
      ∀ v : List Bool, v.length+m=w.length →
        b.event (trace (seed c (v++z))) d=true := by
  obtain ⟨t,h⟩ := h
  obtain ⟨p,d,q,e,f⟩ := b.compact (start c w.length) h
  obtain ⟨x,k,g⟩ := free c p w.length
  let u := x.take (w.length-m)
  let z := x.drop (w.length-m)
  have y : u++z=x := List.take_append_drop _ _
  have sz : z.length=m := by simp only [z,List.length_drop,k];omega
  have len : u.length+m=w.length := by
    have a := congrArg List.length y
    rw [List.length_append] at a
    omega
  refine ⟨z,sz,d,e,?_⟩
  intro v s
  refine (b.same ?_).trans f
  intro i j
  have r : trace (seed c (v++z)) i=trace (seed c x) i := by
    have a : i<start c (v++z).length+z.length := by rw [List.length_append,sz,s];omega
    simpa only [y] using (suffix (v:=u) (by omega) a)
  rw [r]
  by_cases a : i<start c w.length
  · exact (common k (by rw [k];exact a)).trans (q _ a)
  exact g i (by omega) (by unfold stop;omega)

end Rule30.Penta.Post.Literal
