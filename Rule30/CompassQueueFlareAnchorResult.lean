import Rule30.CompassQueueFlareAnchorStream

/-! After any finite number of externally restored writes the same two input sites can select a final ordinary run. The detector and full command panel keep working. A vetoed Drift Switch supplies this exact shield ten ticks after the veto. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

variable {x : Row} {q t n j k : Nat} {a b : Bool}

theorem rhythm (n t : Nat) : beat (11*n+t)=beat t := by
  rw [beat,beat,show 1+(11*n+t)=11*n+(1+t) by omega,Mill.Socket.cycle]

theorem memory (h : Ready x q) (f : Inputs) (n : Nat) (a b : Bool) (t : Nat) :
    twice (readingAt x q f n a b) (11*n+t)=twice (trace (load (run x (11*n)) q a b) 2) t := by
  rw [twice,twice]
  by_cases e : t=0
  · subst t
    by_cases p : n=0
    · subst n;rfl
    have v : readingAt x q f n a b (11*n+0-1)=false := by
      rw [readingAt,branch,if_pos (by omega)]
      change column x q f _=_
      rw [hidden h f _,beat,clock,same (j:=40) (by omega)];decide
    rw [v];simp
  rw [decide_eq_true (by omega : 0<11*n+t),decide_eq_true (by omega : 0<t),
    readingAt,branch,if_neg (by omega),readingAt,branch,if_neg (by omega),
    show 11*n+t-1-11*n=t-1 by omega,Nat.add_sub_cancel_left]
  rfl

def observed (x : Row) (q : Nat) (f : Inputs) (n : Nat) (a b : Bool) (j : Nat) :=
  let t := 11*n+stamp a b j
  panel (branch x q f n a b t) q+16*(twice (readingAt x q f n a b) t).toNat

theorem continued_read (h : Ready x q) (f : Inputs) (n : Nat) (l : Drift.active a b j) :
    decode (observed x q f n a b j)=Drift.source a b j ∧
    (¬CTS.halted (Drift.source a b j) →
      stamp a b (j+1)=stamp a b j+wait (observed x q f n a b j)) := by
  have v : observed x q f n a b j=reading (run x (11*n)) q a b j := by
    dsimp only [observed]
    rw [memory h,branch,if_neg (by omega),Nat.add_sub_cancel_left]
    rfl
  rw [v]
  exact runs (h.lap _) l

theorem alarm (h : Ready x q) (f : Inputs) (n : Nat) (r : a=true ∨ b=false) :
    Hit (readingAt x q f n a b) (11*n+due q b) := by
  have v := signal (h.lap n) r
  have p := v.2.2.2.1
  refine ⟨?_,?_,?_,by omega,?_⟩
  · intro s l
    rw [readingAt,branch]
    split
    · exact hidden h f _
    have u := v.1 (s-11*n) (by omega)
    rw [←rhythm n _,Nat.add_sub_of_le (by omega)] at u
    exact u
  · rw [readingAt,branch,if_neg (by omega),Nat.add_sub_cancel_left]
    exact v.2.1
  · rw [rhythm];exact v.2.2.1
  rw [show 11*n+due q b-1=11*n+(due q b-1) by omega,rhythm]
  exact v.2.2.2.2

theorem quiet (h : Ready x q) (f : Inputs) (n : Nat) :
    Silent (readingAt x q f n false true) := by
  intro t
  rw [readingAt,branch]
  split
  · exact hidden h f _
  rw [identity (h.lap _),←run_add,Nat.add_sub_of_le (by omega)]
  exact h.silent _

theorem first (h : Ready x q) (f : Inputs) (n : Nat) (a b : Bool) :
    (∃t,double (readingAt x q f n a b) t) ↔ Halts CTS.next CTS.halted (Duet.start a b) := by
  rw [Duet.halts]
  constructor
  · rintro ⟨t,v⟩
    apply Classical.byContradiction
    intro l
    have c : a=false ∧ b=true := by cases a <;> cases b <;> simp_all
    rw [c.1,c.2] at v
    exact (quiet h f n).absent _ v
  exact fun r => ⟨_,(alarm h f n r).first.1⟩

theorem generated (h : Ready x q) (n : Nat) :
    let t := 2*n+1
    let c := sample x q false true t
    let d := sample x q false true (t+1)
    c.tape=[true] ∧ d=CTS.next c ∧ d.tape=Duet.table.rules c.phase ∧
    Ready (run x (11*(n+1))) q := by
  dsimp only
  have g := transition h (Drift.running (2*n+1+1))
  rw [g,sample,loop h,if_neg (by omega)]
  exact ⟨rfl,rfl,rfl,h.lap _⟩

open Drift.Scan.Switch (flip mark arrive)

theorem reusable (h : mark x q) : Ready (run (flip x q) 10) q :=
  Drift.Scan.Switch.stopped h (by decide : 7≤10)

theorem west_gate (l : j≤k) :
    let y := run (flip (run (Drift.Scan.yes k) (arrive j)) (k-j)) 10
    Ready y (k-j) ∧ ∀ f : Inputs, ∀n,
      Silent (readingAt y (k-j) f n false true) ∧
      First (double (readingAt y (k-j) f n false false)) (11*n+due (k-j) false) ∧
      First (double (readingAt y (k-j) f n true true)) (11*n+due (k-j) true) := by
  have v := reusable (Drift.Scan.Switch.packet l)
  exact ⟨v,fun f n => ⟨quiet v f n,(alarm v f n (Or.inr rfl)).first,
    (alarm v f n (Or.inl rfl)).first⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
