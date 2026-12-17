import Rule30.BobbinLogicRadixOrbit

/-! Apply one independent correction at each of the five addresses
00j. Each correction leaves the first three symbols unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (jump weight Match)
set_option Elab.async false

structure Patch (n : Nat) (base : Tape) (v : Digit → Tape) (tags u : Tape) : Prop where
  signature : Match u []
  fixed : ∀p s : Tape,p.length=3 → s.length=n →
    ∃r : Tape,act u (p++s)=p++r ∧ r.length=n
  off : ∀p s : Tape,p.length=3 → s.length=n →
    (∀j ∈ tags,p≠port j) → act u (p++s)=p++s
  on : ∀j ∈ tags,∀s : Tape,s.length=n →
    act (u++rep base 25) (port j++s)=port j++act (v j) s

theorem patch (n : Nat) (b : Tape) (v : Digit → Tape)
    (m : ∀j,Match (below (rep b 25) (port j)) (v j)) (tags : Tape) :
    ∃u,Patch n b v tags u := by
  induction tags with
  | nil =>
    exact ⟨[],(Branch.matchValid 0).refl _,fun p s _ l => ⟨s,Action.none _,l⟩,
      fun p s _ _ _ => Action.none _,by simp⟩
  | cons j tags ih =>
    obtain ⟨u,h⟩ := ih
    by_cases e : j∈tags
    · refine ⟨u,h.signature,h.fixed,?_,?_⟩
      · intro p s l g t
        exact h.off p s l g (fun i a => t i (List.mem_cons_of_mem j a))
      intro i a
      rcases List.mem_cons.mp a with rfl|p
      · exact h.on _ e
      exact h.on _ p
    obtain ⟨c,w,z,f,y⟩ := Branch.correctNode n (port j) _ _ (m j)
    have val := Branch.matchValid 0
    have d : Match (w++u) [] := val.both z h.signature
    refine ⟨w++u,d,?_,?_,?_⟩
    · intro p s l g
      rw [Action.append,f _ _ l g]
      split
      · exact h.fixed _ _ l ((Action.length ..).trans g)
      exact h.fixed _ _ l g
    · intro p s l g t
      rw [Action.append,f _ _ l g,if_neg (t _ List.mem_cons_self)]
      exact h.off _ _ l g (fun i a => t i (List.mem_cons_of_mem j a))
    intro i a s l
    rw [List.append_assoc,Action.append,f (port i) s rfl l]
    rcases List.mem_cons.mp a with eq|p
    · subst i
      have r : ∀i∈tags,port j≠port i := by
        intro i a g
        have b : j=i := by simpa [port] using g
        exact e (b.symm ▸ a)
      rw [if_pos rfl,Action.append,h.off _ _ rfl ((Action.length ..).trans l) r,
        Action.extend,show act (rep b 25) (port j)=port j from Affine.three ..,←Action.append,y s l]
    have r : port i≠port j := by
      intro g
      have d : i=j := by simpa [port] using g
      exact e (d ▸ p)
    rw [if_neg r,h.on _ p _ l]

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
