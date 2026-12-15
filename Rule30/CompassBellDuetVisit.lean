import Rule30.CompassBellDuetRun

/-!
The two cursors both advance on the same unedited space-time diagram.
At instruction n the main cursor has advanced at least 1+64n strobes.
The gate output is an ordinary single cell 7 or 21 ticks after the
cursor stops for that instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Duet
open Plan (Target)
open Pulse (Word)
open HeadPilot (q)
open CTS (initial next)

variable {p : Target} {z n t u k m : Nat} {x y r s : Row} {a b : Slot p}
  {d f : Drive p} {l h : Bool} {w : Word}

theorem Lead.forward (g : Lead z a x y b) : ∃ i, y=q.after x i := by
  induction g with
  | stop _ e => obtain ⟨t,_,rfl⟩ := e;exact ⟨t,rfl⟩
  | pop _ e _ ih =>
    obtain ⟨t,_,_,rfl⟩ := e
    obtain ⟨k,rfl⟩ := ih
    exact ⟨t+k,(q.plus ..).symm⟩

theorem Shift.forward (g : Shift a z l h x y r s) :
    ∃ i j, i≤j ∧ r=q.after x i ∧ s=q.after y j := by
  obtain ⟨t,_,c,rfl⟩ := g
  obtain ⟨k,e,u⟩ := c.span
  exact ⟨_,_,by rw [e];exact Nat.mul_le_mul_left k (Nat.le_of_lt (ratio a z l h).2),u,rfl⟩

theorem Write.forward (g : Write z w l d f) :
    ∃ i j, i≤j ∧ f.main=q.after d.main i ∧ f.aux=q.after d.aux j := by
  induction g with
  | empty => exact ⟨0,0,Nat.le_refl _,(q.origin _).symm,(q.origin _).symm⟩
  | append h _ ih =>
    obtain ⟨i,j,a,rfl,rfl⟩ := h.forward
    obtain ⟨u,v,b,c,e⟩ := ih
    exact ⟨i+u,j+v,by omega,by rw [q.plus];exact c,by rw [q.plus];exact e⟩

theorem Track.moves {c : CTS.Config p.prog}
    (g : Track z c a d) (h : Follow z a d f) :
    ∃ i j, 64≤i ∧ f.main=q.after d.main i ∧ f.aux=q.after d.aux j := by
  obtain ⟨k,e,rfl,rfl⟩ := g
  cases l : c.tape with
  | nil =>
    rw [l] at h
    exact False.elim (stationary p z k f h)
  | cons b w =>
    rw [l] at h
    obtain ⟨_,g,u,z'⟩ := h.2
    obtain ⟨_,rfl⟩ := (pop ..).mp u
    obtain ⟨i,j,_,m,v⟩ := z'.forward
    refine ⟨travel p k b w+i,j,Nat.le_trans (space ..) (Nat.le_add_right ..),?_,v⟩
    change _=q.after (delayed p z k (b::w)) _
    rw [q.plus,landed]
    exact m

/-- A mathematical log of the visited rows. The time fields are
measurements, never lookup keys in the transition function. -/
inductive Visit (p : Target) (z : Nat) (x : Row) : Nat → Nat → Nat → Slot p → Drive p → Prop
  | begin {d u} : Setup z x d → d.aux=q.after x u →
      Visit p z x 0 1 u (slot p 0) d
  | more {n t u a d f i j} : Visit p z x n t u a d → Follow z a d f →
      64≤i → f.main=q.after d.main i → f.aux=q.after d.aux j →
      Visit p z x (n+1) (t+i) (u+j) a.next f

theorem Visit.rows (g : Visit p z x n t u a d) :
    d.main=q.after x t ∧ d.aux=q.after x u ∧ 1+64*n≤t := by
  induction g with
  | begin s e => exact ⟨s.1,e,by omega⟩
  | more _ _ h v y ih =>
    rw [v,y,ih.1,ih.2.1,←q.plus,←q.plus]
    exact ⟨rfl,rfl,by omega⟩

theorem Visit.state (g : Visit p z ((code p z).row w) n t u a d) :
    Track z (iterateSource next (initial p.prog w) n) a d := by
  induction g with
  | begin h _ =>
    obtain rfl := (setup ..).mp h
    exact firstTrack ..
  | @more n _ _ a d f _ _ _ h _ _ _ ih =>
    have e (c : CTS.Config p.prog) (k : Nat) :
        iterateSource next c (k+1)=next (iterateSource next c k) := by
      induction k generalizing c with
      | zero => rfl
      | succ k i => exact i _
    rw [e]
    exact ih.advance h

theorem Visit.output (g : Visit p z ((code p z).row w) n t u a d) :
    atTime ((code p z).row w) (32*t+wait a.odd)=true ↔
      p.marked (iterateSource next (initial p.prog w) n) := by
  rw [←physical,←g.rows.1]
  exact g.state.marked

def event (p : Target) (z : Nat) (x : Row) (n : Nat) :=
  ∃ t u a d, Visit p z x n t u a d ∧ atTime x (32*t+wait a.odd)=true

theorem Visit.reached (g : Visit p z ((code p z).row w) n t u a d)
    (h : PulseAt z m a d) : event p z ((code p z).row w) (n+m) := by
  induction h generalizing n t u with
  | now v =>
    exact ⟨_,_,_,_,g,by rw [←physical,←g.rows.1];exact v⟩
  | @later _ _ _ m a _ ih =>
    obtain ⟨i,j,h,e,f⟩ := g.state.moves a
    rw [show n+(m+1)=n+1+m by omega]
    exact ih (.more g a h e f)

theorem exact (p : Target) (z : Nat) (w : Word) (n : Nat) :
    event p z ((code p z).row w) n ↔ p.marked (iterateSource next (initial p.prog w) n) := by
  constructor
  · rintro ⟨_,_,_,_,g,h⟩
    exact g.output.mp h
  intro h
  obtain ⟨d,g,u⟩ := (atInstruction p z w n).mpr h
  obtain ⟨k,e⟩ := g.2.forward
  rw [g.1,←q.plus] at e
  have f := (Visit.begin g e).reached u
  rwa [Nat.zero_add] at f

theorem detection (p : Target) (z : Nat) (w : Word) :
    (∃ n, event p z ((code p z).row w) n) ↔ Halts next p.marked (initial p.prog w) :=
  exists_congr (exact p z w)

end Rule30.Rotor.Front.Pair.Compass.Bell.Duet
