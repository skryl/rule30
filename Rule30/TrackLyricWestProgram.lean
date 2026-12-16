import Rule30.TrackLyricWestRegister

/-! Starting the one-register reader at any real expanded launch is
enough to recover the full halting problem on the original board.
No schedule, authorizations or source data are consulted afterwards. -/
namespace Rule30.TrackLyric.West.Clock
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Empty (expanded)
open Digits (atHead)
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1050

def trace (p : CTS.Program) (w : Word) := raw p ((Queue.code p).row w)
def accepts (p : CTS.Program) (T : Nat) (x : Row) :=
  ∃r,rings p T (raw p x) r

def valid (p : CTS.Program) (w : Word) (r : Nat) :=
  ∃k t,opening p w k t ∧ expanded p w k ∧
    (r=t+1 ∨ (r=atHead p t ∧ line p w k≠[]))

variable {p : CTS.Program} {w : Word} {T k t r j s : Nat}

theorem answer (o : opening p w k t) (m : expanded p w k) (z : w≠[]) :
    alarm p (t+1) (trace p w (t+1))=true ↔ line p w k=[] := by
  rw [alarm,westCheck o,Bool.true_and]
  exact reading o m z

theorem headQuiet (o : opening p w k t) :
    alarm p (atHead p t) (trace p w (atHead p t))=false := by
  rw [alarm,headCheck o,Bool.false_and]

theorem take (o : opening p w k t) (m : expanded p w k) (z : w≠[])
    (l : line p w k≠[]) :
    ∃s,opening p w (k+1) s ∧ expanded p w (k+1) ∧
      next p (atHead p t) (trace p w (atHead p t))=s+1 := by
  obtain ⟨a,v,e⟩ := List.exists_cons_of_ne_nil l
  exact ⟨_,advance o e,Nat.lt_of_lt_of_le m (lengthNext ..),delay o m z e⟩

theorem scheduled (z : w≠[]) (b : valid p w T) (h : visit p T (trace p w) r) :
    valid p w r := by
  induction h with
  | start => exact b
  | @step r v f ih =>
    obtain ⟨k,t,o,m,q⟩ := ih
    rcases q with rfl|⟨rfl,l⟩
    · have g : line p w k≠[] := fun a => by rw [(answer o m z).mpr a] at f;contradiction
      exact ⟨k,t,o,m,.inr ⟨prologue o _,g⟩⟩
    obtain ⟨s,u,y,d⟩ := take o m z l
    exact ⟨k+1,s,u,y,.inl d⟩

theorem cause (z : w≠[]) (b : valid p w T) (h : rings p T (trace p w) r) :
    ∃k t,opening p w k t ∧ line p w k=[] ∧ r=t+1 := by
  obtain ⟨k,t,o,m,q⟩ := scheduled z b (exactVisit.mp h.1)
  rcases q with rfl|⟨rfl,_⟩
  · exact ⟨k,t,o,(answer o m z).mp h.2,rfl⟩
  have := h.2
  rw [headQuiet o] at this
  contradiction

theorem continuing (z : w≠[]) (o : opening p w k t) (m : expanded p w k)
    (h : ¬accepts p (t+1) ((Queue.code p).row w)) (d : k≤j) :
    ∃s,opening p w j s ∧ expanded p w j ∧ visit p (t+1) (trace p w) (s+1) := by
  induction d with
  | refl => exact ⟨t,o,m,.start⟩
  | @step i d ih =>
    obtain ⟨u,a,b,v⟩ := ih
    have q : alarm p (u+1) (trace p w (u+1))=false := by
      apply Bool.eq_false_iff.mpr
      exact fun f => h ⟨u+1,exactVisit.mpr v,f⟩
    have g : line p w i≠[] := fun a' => by rw [(answer a b z).mpr a'] at q;contradiction
    have r := visit.step v q
    rw [prologue a] at r
    have y := visit.step r (headQuiet a)
    obtain ⟨s,c,e,f⟩ := take a b z g
    rw [f] at y
    exact ⟨s,c,e,y⟩

theorem complete (z : w≠[]) (o : opening p w k t) (m : expanded p w k) :
    accepts p (t+1) ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨r,a⟩
    obtain ⟨j,_,_,e,_⟩ := cause z ⟨k,t,o,m,.inl rfl⟩ a
    exact ⟨j,e⟩
  rintro ⟨j,a⟩
  apply Classical.byContradiction
  intro y
  obtain ⟨s,b,c,v⟩ := continuing z o m y (Nat.le_max_left k j)
  have g : line p w (max k j)≠[] :=
    fun f => y ⟨s+1,exactVisit.mpr v,(answer b c z).mpr f⟩
  exact Nat.not_lt_of_le (Nat.le_max_right k j) (Empty.beforeEnd g a)

end Rule30.TrackLyric.West.Clock
