import Rule30.BobbinLogicTailPrimeEpochSwitchStripEscape

/-! Every executed nonzero test forces an actual 10 instruction
within nine more ticks. This includes the branch with data 11
and an immediately following zero pair. -/
namespace Rule30.WriteChain.Strip

variable {w : Word}

theorem Pair.leave (h : Pair w false false) (e : atBit w 4=true) :
    skip (tick w)=1 ∧ High (tick (tick w)) := by
  have p : atBit (raw true (tick w)) 2=true := by
    rw [holds h.1.still]
    simp only [atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2,e]
    rfl
  have a : pad (skip (tick w)) (tick (tick w))=raw true (tick w) := join _
  rw [←a] at p
  have q := h.xx
  have s : skip (tick w)=1 := by
    cases v : skip (tick w) with
    | zero => omega
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [v] at p
        contradiction
  rw [s] at p
  exact ⟨s,h.released s p⟩

theorem Pair.after (h : Pair w true true) (e : Next w=false) :
    High (evolve w 4) := by
  have k := h.yy
  rw [e] at k
  suffices r : atBit (tick (tick w)) 4=true from (k.leave r).2
  have t : Test w=true := by rw [Test,h.2.1];rfl
  have l : atBit w 4=false ∧ atBit w 5=false := by simpa [Next] using e
  rw [holds (h.1.retry t),holds h.1.still]
  simp only [atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2,l.1,l.2]
  cases atBit w 6 <;> decide

theorem Pair.continuation (h : Pair w true true) :
    if Next w then Pair (evolve w 4) true false else High (evolve w 4) := by
  cases e : Next w with
  | false => exact h.after e
  | true =>
    have k := h.yy
    rw [e] at k
    exact k.xy

theorem High.tail (h : High w) :
    Pair (tick w) true false ∨ Pair (tick w) false true ∨
      (Pair (tick w) true true ∧ Next (tick w)=true) := by
  have z := sign w h.1 h.2.1
  have g := (highRetry h.1 h.2.1 h.2.2).1
  have x : atBit (tick w) 2=(!atBit w 3) := by
    rw [holds z,atRaw,atBit,h.2.1,h.2.2]
    simp [localRule]
  have y : atBit (tick w) 3=(atBit w 3 || atBit w 4) := by
    rw [holds z,atRaw,atBit,h.2.2]
    simp [localRule]
  cases p : atBit w 3 with
  | true =>
    rw [p] at x y
    exact Or.inr (Or.inl ⟨g,x,y⟩)
  | false =>
    rw [p] at x y
    cases q : atBit w 4 with
    | false =>
      rw [q] at y
      exact Or.inl ⟨g,x,y⟩
    | true =>
      rw [q] at y
      have k : atBit (tick w) 4=true := by rw [holds z,atRaw,atBit,p,q];rfl
      exact Or.inr (Or.inr ⟨⟨g,x,y⟩,by rw [Next,k];rfl⟩)

theorem High.soon (h : High w) : ∃i,i≤5 ∧ Pair (evolve w i) true false := by
  rcases h.tail with p|p|⟨p,q⟩
  · exact ⟨1,by decide,p⟩
  · exact ⟨3,by decide,p.xy⟩
  have l := p.yy
  rw [q] at l
  exact ⟨5,by decide,l.xy⟩

theorem Retry.soon (h : Retry w) : ∃i,i≤9 ∧ Pair (evolve w i) true false := by
  have r : Pair w (atBit w 2) (atBit w 3) := ⟨h.1,rfl,rfl⟩
  cases a : atBit w 2 <;> cases b : atBit w 3 <;> rw [a,b] at r
  · have t := h.2
    rw [Test,a,b] at t
    contradiction
  · exact ⟨2,by decide,r.xy⟩
  · exact ⟨0,by decide,r⟩
  cases e : Next w with
  | true =>
    have k := r.yy
    rw [e] at k
    exact ⟨4,by decide,k.xy⟩
  | false =>
    obtain ⟨i,l,m⟩ := (r.after e).soon
    exact ⟨4+i,by omega,by rw [add];exact m⟩

end Rule30.WriteChain.Strip
