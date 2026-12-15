import Rule30.TwoFiveRateHeader

/-!
Recover the current configuration from an arbitrary active cursor
without the initial registers, selected branch or elapsed time.
-/
namespace Rule30.Two.Feedback.Five.Rate
set_option maxRecDepth 3500

def Recorded (z : Cursor) (w : Stock) :=
  ∃ u t, Field .first z w.base u ∧ Field .second u w.extra t ∧ marked t .push

def Remaining (z : Cursor) (w : Stock) (m e : Nat) :=
  ∃ u t, Field .both z m u ∧ Field .extra u e t ∧ marked t .cross ∧ Recorded t.next w

def Outgoing (z : Cursor) :=
  marked z .push ∨ (marked z .cross ∧
    (marked z.next .both ∨ marked z.next .extra ∨ marked z.next .cross))

inductive Reads (z : Cursor) : Config PC → Prop where
  | outward {n w u} (i : Outgoing z) (a : Field .push z n u) (g : marked u .cross)
      (h : Remaining u.next w w.base w.extra) : Reads z (down w n z.tag)
  | back {m e w} (i : ¬Outgoing z) (a : Remaining z w m e) :
      Reads z (up w m e z.mode (z.mode ^^ z.tag))

variable {z : Cursor} {w w' : Stock} {m e m' e' n k : Nat} {b p : Bool} {v : Row}

theorem Recorded.unique (a : Recorded z w) (h : Recorded z w') : w=w' := by
  obtain ⟨u,_,i,j,_⟩ := a
  obtain ⟨u',_,g,f,_⟩ := h
  obtain ⟨t,rfl⟩ := i.unique g
  have q := (j.unique f).1
  cases w;cases w'
  simp only at t q
  simp [t,q]

theorem Remaining.unique (a : Remaining z w m e) (h : Remaining z w' m' e') :
    m=m' ∧ e=e' ∧ w=w' := by
  obtain ⟨u,t,i,j,_,g⟩ := a
  obtain ⟨u',t',f,l,_,k⟩ := h
  obtain ⟨x,rfl⟩ := i.unique f
  obtain ⟨y,rfl⟩ := j.unique l
  exact ⟨x,y,g.unique k⟩

theorem Reads.unique {c d : Config PC} (h : Reads z c) (a : Reads z d) : c=d := by
  cases h with
  | outward i j _ l =>
    cases a with
    | outward _ f _ k =>
      obtain ⟨rfl,rfl⟩ := j.unique f
      rw [(l.unique k).2.2]
    | back q _ => exact False.elim (q i)
  | back q l =>
    cases a with
    | outward i _ _ _ => exact False.elim (q i)
    | back _ f =>
      obtain ⟨rfl,rfl,rfl⟩ := l.unique f
      rfl

theorem Carries.recorded (a : Carries z (record w)) : Recorded z w := by
  unfold record at a
  have s {u : Cursor} (f : Carries u (unit .push)) : marked u .push :=
    f.header (qs:=[140453,Maps.first (k₂ .push),140453]) rfl
  obtain ⟨u,i,g⟩ := a.field (by
    intro t q h
    cases d : w.extra with
    | zero =>
      rw [d,copies] at q
      exact absurd (single h (s q)) (by decide)
    | succ e =>
      rw [d,copies] at q
      exact absurd (single h q.front) (by decide))
  obtain ⟨t,j,f⟩ := g.field (fun _ q h => absurd (single h (s q)) (by decide))
  exact ⟨u,t,i,j,s f⟩

theorem Carries.remaining (a : Carries z (ret w m e)) : Remaining z w m e := by
  unfold ret at a
  obtain ⟨u,i,g⟩ := a.field (by
    intro t q h
    cases e <;> rw [copies] at q <;> exact absurd (single h q.front) (by decide))
  obtain ⟨t,j,f⟩ := g.field (fun _ q h => absurd (single h q.front) (by decide))
  exact ⟨u,t,i,j,f.front,f.next.recorded⟩

theorem Forward.read (a : Forward v k w n b) :
    Reads ⟨v,origin (outward w n) k⟩ (down w n b) := by
  let z := Cursor.mk v (origin (outward w n) k)
  have q : Carries z (outward w n) := ⟨_,_,a.ready,rfl⟩
  have p : z.tag=b := a.mode
  unfold outward at q
  obtain ⟨u,i,g⟩ := q.field (fun _ c h => absurd (single h c.front) (by decide))
  have j := g.next
  have t : Outgoing z := by
    cases n with
    | succ n =>
      rw [copies] at q
      exact .inl q.front
    | zero =>
      rw [copies] at q
      exact .inr ⟨q.front,q.next.ret_start⟩
  rw [← p]
  exact .outward t i g.front j.remaining

theorem Back.config (a : Back v k w m e b p) :
    Reads ⟨v,origin (ret w m e) k⟩ (up w m e b p) := by
  let z := Cursor.mk v (origin (ret w m e) k)
  have q : Carries z (ret w m e) := ⟨_,_,a.ready,rfl⟩
  have s : z.mode=b := a.read.1
  have t : (z.mode ^^ z.tag)=p := by
    rw [s,show z.tag=(b ^^ p) from a.read.2.1]
    cases b <;> cases p <;> rfl
  have d : ¬Outgoing z := by
    have l : (marked z .both ∨ marked z .extra) ∨
        (marked z .cross ∧ Carries z.next (record w)) := by
      cases m with
      | succ m =>
        rw [ret,copies] at q
        exact .inl (.inl q.front)
      | zero =>
        cases e with
        | succ e =>
          rw [ret,copies,copies] at q
          exact .inl (.inr q.front)
        | zero =>
          rw [ret,copies,copies] at q
          exact .inr ⟨q.front,q.next⟩
    rintro (i|⟨i,j⟩)
    · rcases q.ret_start with f|f|f <;> exact absurd (single i f) (by decide)
    rcases l with (f|f)|⟨_,f⟩
    · exact absurd (single i f) (by decide)
    · exact absurd (single i f) (by decide)
    rcases j with j|j|j <;> rcases f.record_start with h|h|h <;>
      exact absurd (single j h) (by decide)
  have f := Reads.back d q.remaining
  rw [t,s] at f
  exact f

end Rule30.Two.Feedback.Five.Rate
