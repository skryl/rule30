import Rule30.WatchHeadSieveHistory

/-! A phase-four test independent of site 33. From an armed prefix,
that one cell decides between a report and permanent silence.
The guard remains valid under arbitrary changes above site 459. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (build clock)
open Watched (Match)

def assign (x : Nat) (b : Bool) := if x.testBit 32=b then x else x ^^^ 2^32

theorem bit (x : Nat) (b : Bool) (j : Nat) :
    (assign x b).testBit j=if j=32 then b else x.testBit j := by
  unfold assign
  split
  · split <;> simp_all
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : j=32
  · subst j;cases b <;> simp_all
  simp [e,Ne.symm e]

theorem placedPin (x : Nat) (b : Bool) :
    trial (panel x) 33 b=panel (assign x b) := by
  by_cases e : x.testBit 32=b
  · rw [assign,if_pos e,←e]
    have h : panel x 33=x.testBit 32 := Watched.Control.right _ _ 32
    rw [←h,identity]
  rw [assign,if_neg e]
  have h : (!(panel x 33))=b := by
    rw [show panel x 33=x.testBit 32 from Watched.Control.right _ _ 32]
    cases b <;> simp_all
  have r := rev 4 x 32
  change flip (panel x) 33=panel (x ^^^ 2^32) at r
  rw [flip,h] at r
  exact r

def lit (x : Nat) := x/64%2^27==0x12ae8f

theorem reported {x n t : Nat} (h : avoid lit n t x=true) :
    Report (build (Watched.Control.ground t) x) n := by
  induction n generalizing t x with
  | zero =>
    rw [avoid,lit,beq_iff_eq] at h
    exact ⟨(compare _ _).mpr h,fun j l => by omega⟩
  | succ n ih =>
    rw [avoid,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    have s : clock t=false → x.testBit 0=false :=
      fun e => h.1.2.resolve_left (by rw [e];decide)
    have step : run (build (Watched.Control.ground t) x) 1=
        build (Watched.Control.ground (t+1)) (Watched.tick (clock t) x) := Sentry.step t x s
    obtain ⟨a,b⟩ := ih h.2
    refine ⟨by rw [Nat.add_comm,run_add,step];exact a,?_⟩
    intro i l
    cases i with
    | zero => rw [run,compare];exact bne_iff_ne.mp h.1.1
    | succ j =>
      rw [show j+1=1+j by omega,run_add,step]
      exact b _ (by omega)

private theorem sameTrace {ok : Nat → Bool}
    (localEnd : ∀ x y, Match x y 33 → ok x=ok y)
    {x y n : Nat} (m : Match x y (33+n)) (t : Nat) :
    avoid ok n t x=avoid ok n t y := by
  induction n generalizing t x y with
  | zero => exact localEnd _ _ m
  | succ n ih =>
    have h := (m.restrict (m:=33) (by omega)).clip
    rw [avoid,avoid,show x/64%2^27=y/64%2^27 by omega,m 0 (by omega),
      ih (m.tick (clock t)) (t+1)]

def armed (x d : Nat) :=
  avoid lit d 4 (assign x false) && avoid endSafe 426 4 (assign x true)

theorem independent {x y d : Nat} (l : d≤426)
    (m : ∀ j<459, j≠32 → x.testBit j=y.testBit j) : armed x d=armed y d := by
  have q (b : Bool) : Match (assign x b) (assign y b) 459 := by
    intro j h
    rw [bit,bit]
    split
    · rfl
    exact m j h (by assumption)
  have a : ∀ x y, Match x y 33 → lit x=lit y := by
    intro v w p
    have u := p.clip
    rw [lit,lit,show v/64%2^27=w/64%2^27 by omega]
  have b : ∀ x y, Match x y 33 → endSafe x=endSafe y := by
    intro v w p
    have u := p.clip
    rw [endSafe,endSafe,show v%8192=w%8192 by omega]
  rw [armed,armed,sameTrace a (n:=d) ((q false).restrict (by omega)),
    sameTrace b (n:=426) (q true)]

theorem switch {x d : Nat} (h : armed x d=true) :
    Report (trial (panel x) 33 false) d ∧
    ¬guarded.eventually (trial (panel x) 33 true) := by
  rw [armed,Bool.and_eq_true] at h
  rw [placedPin,placedPin]
  exact ⟨reported h.1,rejected h.2 (by decide)⟩

theorem selection {x d : Nat} (h : armed x d=true) (b : Bool) :
    guarded.eventually (trial (panel x) 33 b) ↔ b=false := by
  obtain ⟨r,v⟩ := switch h
  cases b
  · exact ⟨fun _ => rfl,fun _ => ⟨_,r.1⟩⟩
  exact ⟨fun g => False.elim (v g),fun g => False.elim (Bool.false_ne_true g.symm)⟩

theorem outcomeAt {x d : Nat} (h : armed x d=true) :
    if x.testBit 32 then ¬guarded.eventually (panel x) else Report (panel x) d := by
  have a := identity (panel x) 33
  rw [show panel x 33=x.testBit 32 from Watched.Control.right _ _ 32] at a
  obtain ⟨r,v⟩ := switch h
  cases p : x.testBit 32
  · rw [p] at a;rw [←a];exact r
  rw [p] at a;rw [←a];exact v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
