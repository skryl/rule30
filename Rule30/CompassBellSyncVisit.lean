import Rule30.CompassBellSyncRun

/-!
The single current row moves forward on the original installed orbit.
The marked bit is the physical cell one tick after the parity-selected
display. The time and instruction indices below record an observation
for the proof. The receiver does not retain those indices.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open Plan (Target)
open Pulse (Word)
open CTS (initial next)
open HeadPilot (q live)
open Duet (Slot slot)

variable {p : Target} {z j n t m : Nat} {a : Slot p} {d f : Desk p}
  {x : Row} {w : Word}

def position (p : Target) (z j : Nat) (w : Word) :=
  base z (j+w.length)+age p z j w

theorem initialRow (p : Target) (z : Nat) (w : Word) :
    q.after ((code p z).row w) (base z (0+w.length)+1)=rowAt p z 0 w := by
  rw [encoded,row,Ring.advance,rowAt,age,show unit 0=1 from rfl]
  apply congrArg live
  omega

theorem monotone (z i m : Nat) : base z i≤base z (i+m) := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => rw [Nat.add_succ,baseNext];omega

theorem separation (p : Target) (z j : Nat) (b : Bool) (w v : Word) :
    position p z j (b::w)+64≤position p z (j+1) (w++v) := by
  have f := monotone z (j+1+w.length) v.length
  have h := agePop p z j b w
  have g := Duet.space p j b w
  have e : age p z (j+1) w+gain p z (j+1+w.length) w.isEmpty v=
      age p z (j+1) (w++v) := by
    rw [age,Nat.add_right_comm,added,age]
  rw [position,position,endPop,List.length_append,←Nat.add_assoc (j+1) w.length]
  omega

theorem Track.moves {c : CTS.Config p.prog} (h : Track z c a d) (g : Follow z a d f) :
    ∃ i, 64≤i ∧ f.row=q.after d.row i := by
  obtain ⟨k,_,rfl,rfl⟩ := h
  cases l : c.tape with
  | nil => rw [l] at g;exact False.elim (stationary p z k f g)
  | cons b w =>
    rw [l] at g
    rw [(follow ..).mp g]
    let x := position p z k (b::w)
    let y := position p z (k+1) (w++emit p k b)
    have e : x+64≤y := separation ..
    refine ⟨y-x,by omega,?_⟩
    change live y=q.after (live x) _
    rw [Ring.advance,Nat.add_sub_of_le (by omega : x≤y)]

inductive Visit (p : Target) (z : Nat) (x : Row) : Nat → Nat → Slot p → Desk p → Prop
  | begin {d t} : Setup z x d → 1≤t → d.row=q.after x t →
      Visit p z x 0 t (slot p 0) d
  | more {n t a d f i} : Visit p z x n t a d → Follow z a d f →
      64≤i → f.row=q.after d.row i → Visit p z x (n+1) (t+i) a.next f

theorem Visit.row (g : Visit p z x n t a d) :
    d.row=q.after x t ∧ 1+64*n≤t := by
  induction g with
  | begin _ h e => exact ⟨e,by omega⟩
  | more _ _ h v ih =>
    rw [v,ih.1,←q.plus]
    exact ⟨rfl,by omega⟩

theorem Visit.state (g : Visit p z ((code p z).row w) n t a d) :
    Track z (iterateSource next (initial p.prog w) n) a d := by
  induction g with
  | begin h _ _ =>
    obtain rfl := (setup ..).mp h
    exact firstTrack ..
  | @more n _ a d f _ _ h _ _ ih =>
    have e (c : CTS.Config p.prog) (k : Nat) :
        iterateSource next c (k+1)=next (iterateSource next c k) := by
      induction k generalizing c with
      | zero => rfl
      | succ k i => exact i _
    rw [e]
    exact ih.advance h

theorem Visit.output (g : Visit p z ((code p z).row w) n t a d) :
    atTime ((code p z).row w) (32*t+wait z a.odd d.tail.odd)=true ↔
      p.marked (iterateSource next (initial p.prog w) n) := by
  rw [←physical,←g.row.1]
  exact g.state.marked

def event (p : Target) (z : Nat) (x : Row) (n : Nat) :=
  ∃ t a d, Visit p z x n t a d ∧ atTime x (32*t+wait z a.odd d.tail.odd)=true

theorem Visit.reached (g : Visit p z ((code p z).row w) n t a d)
    (h : PulseAt z m a d) : event p z ((code p z).row w) (n+m) := by
  induction h generalizing n t with
  | now v =>
    exact ⟨_,_,_,g,by rw [←physical,←g.row.1];exact v⟩
  | @later _ _ _ m a _ ih =>
    obtain ⟨i,h,e⟩ := g.state.moves a
    rw [show n+(m+1)=n+1+m by omega]
    exact ih (.more g a h e)

theorem exact (p : Target) (z : Nat) (w : Word) (n : Nat) :
    event p z ((code p z).row w) n ↔ p.marked (iterateSource next (initial p.prog w) n) := by
  constructor
  · rintro ⟨_,_,_,g,h⟩
    exact g.output.mp h
  intro h
  obtain ⟨d,g,u⟩ := (atInstruction p z w n).mpr h
  obtain rfl := (setup ..).mp g
  have v : Visit p z ((code p z).row w) 0 (base z (0+w.length)+1) (slot p 0) (desk p z 0 w) :=
    .begin g (by omega) (by simp only [desk,initialRow])
  have f := v.reached u
  rwa [Nat.zero_add] at f

theorem detection (p : Target) (z : Nat) (w : Word) :
    (∃ n, event p z ((code p z).row w) n) ↔ Halts next p.marked (initial p.prog w) :=
  exists_congr (exact p z w)

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
