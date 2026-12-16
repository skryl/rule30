import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarrySource

/-!
The first generated exclusive-or letter chooses between stopping
and entering an infinite sequence of eighteen-command rewrites.
At each rewrite the high bit appends the new exclusive-or value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry

def value (y x : Bool) : Nat → Bool
  | 0 => x
  | k+1 => value y x k ^^ y

def lap (n : Nat) (y : Bool) (k : Nat) := loopAt n y+18*k

variable {n i j : Nat} {y x : Bool}

theorem again (h : (x ^^ y)=false) (n k : Nat) :
    source (input n y x) (lap n y k)=cfg (loopPhase y) (U (value y x k)) := by
  induction k with
  | zero =>
    rw [lap,Nat.mul_zero,Nat.add_zero,decision,h,if_neg (by decide),value]
    rw [(by decide : ∀x y : Bool,(x ^^ y)=false → x=y) _ _ h]
  | succ k ih =>
    rw [lap,Nat.mul_succ,←Nat.add_assoc,←lap,source,plus,←source,ih,transform_step,value]

theorem permanent (w : Tape) (l : i≤j) (e : CTS.halted (source w i)) :
    CTS.halted (source w j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [source,plus,←source]
  have h : ∀s : Config,CTS.halted s → after s k=s := by
    clear l
    intro s
    cases s with
    | mk p a =>
      intro h
      change a=[] at h
      subst a
      induction k with
      | zero => rfl
      | succ k ih => exact ih
  rw [h _ e]
  exact e

theorem last_live (n : Nat) (y x : Bool) :
    ¬CTS.halted (source (input n y x) (testAt n y+3)) := by
  rw [source,plus,←source,transformed]
  cases y <;> cases x <;> intro e <;> exact List.cons_ne_nil _ _ e

theorem exhausted (n i : Nat) (y x : Bool) :
    CTS.halted (source (input n y x) i) ↔ (x ^^ y)=true ∧ loopAt n y≤i := by
  constructor
  · intro h
    have s : loopAt n y≤i := by
      by_cases e : i≤testAt n y+3
      · exact (last_live n y x (permanent _ e h)).elim
      unfold loopAt;omega
    refine ⟨?_,s⟩
    by_cases k : (x ^^ y)=true
    · exact k
    have g := permanent _ (show i≤lap n y i by unfold lap;omega) h
    rw [again (Bool.eq_false_iff.mpr k)] at g
    exact (List.cons_ne_nil _ _ g).elim
  rintro ⟨k,l⟩
  apply permanent _ l
  rw [decision,k,if_pos rfl]
  rfl

theorem halts (n : Nat) (y x : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program (input n y x)) ↔ (x ^^ y)=true := by
  constructor
  · rintro ⟨i,h⟩
    exact ((exhausted n i y x).mp h).1
  exact fun h => ⟨_,(exhausted n (loopAt n y) y x).mpr ⟨h,Nat.le_refl _⟩⟩

theorem generated (n : Nat) (y x : Bool) :
    let s := source (input n y x) (firstAt n y+x.toNat)
    let t := source (input n y x) (testAt n y+1)
    writes s (T (x ^^ y)) ∧
    (CTS.next s).tape[s.tape.tail.length+1]?=some (x ^^ y) ∧
    t=after (CTS.next s) (s.tape.tail.length+1) ∧ t.tape.head?=some (x ^^ y) := by
  dsimp only
  rw [source,plus,←source,present,source,plus,←source,transformed]
  cases y <;> cases x <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem tested (n : Nat) (y x : Bool) :
    let s := source (input n y x) (testAt n y+(x ^^ y).toNat)
    writes s (if x ^^ y then [] else U y) := by
  dsimp only
  rw [source,plus,←source,transformed]
  cases y <;> cases x <;> exact ⟨rfl,rfl,rfl⟩

theorem child (y x : Bool) :
    let s := after (cfg (loopPhase y) (U x)) x.toNat
    let t := after (cfg (loopPhase y) (U (x ^^ y))) 1
    writes s (U (x ^^ y)) ∧
    (CTS.next s).tape[s.tape.tail.length+1]?=some (x ^^ y) ∧
    t=after (CTS.next s) (s.tape.tail.length+1) ∧ t.tape.head?=some (x ^^ y) := by
  cases y <;> cases x <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem lineage (h : (x ^^ y)=false) (n k : Nat) :
    let b := value y x k
    let s := source (input n y x) (lap n y k+b.toNat)
    let t := source (input n y x) (lap n y (k+1)+1)
    writes s (U (b ^^ y)) ∧
    (CTS.next s).tape[s.tape.tail.length+1]?=some (b ^^ y) ∧
    t=after (CTS.next s) (s.tape.tail.length+1) ∧ t.tape.head?=some (b ^^ y) := by
  dsimp only
  rw [source,plus,←source,again h,source,plus,←source,again h,value]
  exact child _ _

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
