import Rule30.CompassBellHeadsRun

/-!
At each recognized instruction the first two heads are aligned
at the main strobe, and the third is at a strobe of the very
same history. The delivered mark is one literal cell at ray 9.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open HeadPilot (q live)
open Plan (Target)
open Pulse (Word)
open CTS (next initial)
open Duet (slot Slot delayed)

variable {p : Target} {z n t u m : Nat} {x : Row} {a : Slot p}
  {d f : Station p} {w : Word}

def clock (d : Station p) := match d.aux with
  | none => d.main
  | some (y,_) => y

theorem mainTime (p : Target) (z j : Nat) (b : Bool) (w v : Word) :
    ∃ i, 64≤i ∧ delayed p z (j+1) (w++v)=q.after (delayed p z j (b::w)) i := by
  refine ⟨Duet.travel p j b w+gain p z (j+1+w.length) w.isEmpty v,
    Nat.le_trans (Duet.space ..) (Nat.le_add_right ..),?_⟩
  rw [q.plus,Duet.landed,delayed,delayed,Ring.advance,Nat.add_right_comm,added]

theorem edgeLe (z i n : Nat) : edge z i≤edge z (i+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Nat.add_succ,increase];omega

theorem auxTime (p : Target) (z j : Nat) (b : Bool) (w v : Word) (old : Bool) :
    ∃ i, clock (station p z (j+1) (w++v) (old || !v.isEmpty))=
      q.after (clock (station p z j (b::w) old)) i := by
  have e : j+(b::w).length=j+1+w.length := by rw [List.length_cons];omega
  have g : edge z (j+(b::w).length)≤edge z (j+1+(w++v).length) := by
    rw [e,List.length_append,←Nat.add_assoc]
    exact edgeLe ..
  cases old with
  | true =>
    let k := j+(b::w).length
    let l := j+1+(w++v).length
    refine ⟨edge z l-edge z k,?_⟩
    change live (edge z l)=q.after (live (edge z k)) _
    rw [Ring.advance,Nat.add_sub_of_le g]
  | false =>
    cases v with
    | nil =>
      obtain ⟨i,_,h⟩ := mainTime p z j b w []
      exact ⟨i,h⟩
    | cons r v =>
      let k := launch p z j (b::w)+unit j
      let l := j+1+(w++r::v).length
      have a : k≤edge z l := Nat.le_trans (bound p z j (b::w)) g
      refine ⟨edge z l-k,?_⟩
      change live (edge z l)=q.after (live k) _
      rw [Ring.advance,Nat.add_sub_of_le a]

theorem Track.moves {c : CTS.Config p.prog} (h : Track z c a d) (g : Follow z a d f) :
    ∃ i j, 64≤i ∧ f.main=q.after d.main i ∧ clock f=q.after (clock d) j := by
  obtain ⟨k,old,e,rfl,rfl⟩ := h
  cases l : c.tape with
  | nil =>
    rw [l] at g
    exact False.elim (stationary p z k old f g)
  | cons b w =>
    rw [l] at g
    rw [(follow ..).mp g]
    obtain ⟨i,m,x⟩ := mainTime p z k b w (emit p k b)
    obtain ⟨j,y⟩ := auxTime p z k b w (emit p k b) old
    exact ⟨i,j,m,x,y⟩

inductive Visit (p : Target) (z : Nat) (x : Row) :
    Nat → Nat → Nat → Slot p → Station p → Prop
  | begin : Visit p z x 0 1 1 (slot p 0) (start p x)
  | more {n t u a d f i j} : Visit p z x n t u a d → Follow z a d f →
      64≤i → f.main=q.after d.main i → clock f=q.after (clock d) j →
      Visit p z x (n+1) (t+i) (u+j) a.next f

theorem Visit.rows (g : Visit p z x n t u a d) :
    d.main=q.after x t ∧ clock d=q.after x u ∧ 1+64*n≤t := by
  induction g with
  | begin => simp [clock,start]
  | more _ _ h v y ih =>
    rw [v,y,ih.1,ih.2.1,←q.plus,←q.plus]
    exact ⟨rfl,rfl,by omega⟩

theorem Visit.state (g : Visit p z ((code p z).row w) n t u a d) :
    Track z (iterateSource next (initial p.prog w) n) a d := by
  induction g with
  | begin => exact first ..
  | @more n _ _ a d f _ _ _ h _ _ _ ih =>
    have e (c : CTS.Config p.prog) (k : Nat) :
        iterateSource next c (k+1)=next (iterateSource next c k) := by
      induction k generalizing c with
      | zero => rfl
      | succ k i => exact i _
    rw [e]
    exact ih.advance h

theorem Visit.output (g : Visit p z ((code p z).row w) n t u a d) :
    atTime ((code p z).row w) (32*t+Duet.wait a.odd)=true ↔
      p.marked (iterateSource next (initial p.prog w) n) := by
  rw [←Duet.physical,←g.rows.1]
  exact g.state.marked

def event (p : Target) (z : Nat) (x : Row) (n : Nat) :=
  ∃ t u a d, Visit p z x n t u a d ∧ atTime x (32*t+Duet.wait a.odd)=true

theorem Visit.reached (g : Visit p z ((code p z).row w) n t u a d)
    (h : PulseAt z m a d) : event p z ((code p z).row w) (n+m) := by
  induction h generalizing n t u with
  | now v =>
    exact ⟨_,_,_,_,g,by rw [←Duet.physical,←g.rows.1];exact v⟩
  | @later _ _ _ m a _ ih =>
    obtain ⟨i,j,h,e,f⟩ := g.state.moves a
    rw [show n+(m+1)=n+1+m by omega]
    exact ih (.more g a h e f)

theorem detected (p : Target) (z : Nat) (w : Word) (n : Nat) :
    event p z ((code p z).row w) n ↔ p.marked (iterateSource next (initial p.prog w) n) := by
  constructor
  · rintro ⟨_,_,_,_,g,h⟩
    exact g.output.mp h
  intro h
  have f := (Visit.begin (p:=p) (z:=z) (x:=(code p z).row w)).reached ((exact p z w n).mpr h)
  rwa [Nat.zero_add] at f

theorem detection (p : Target) (z : Nat) (w : Word) :
    (∃ n, event p z ((code p z).row w) n) ↔ Halts next p.marked (initial p.prog w) :=
  exists_congr (detected p z w)

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
