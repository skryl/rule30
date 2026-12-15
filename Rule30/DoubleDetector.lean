import Rule30.DoubleTimeline

/-!
Every tick can be read at the same eleven sites. The low nine sites
enable the test. On an enabled row the two adjacent active-low wires
feed an active-low AND at the next tick.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass
open Four.Signed (alarm)
open Switch (Strip)

def marked (x : Row) : Bool := decide (∀ i : Fin 9, x i.val=(167:Nat).testBit i.val)

def flags (x : Row) : Nat := (if x 9 then 0 else 1) + (if x 10 then 0 else 2)
def signal (x : Row) : Nat := if marked x then flags x else 0

/-- Exact exclusion of spurious markers, including a marker with both
flags inactive, which would otherwise decode to zero. -/
def Report (x : Row) (v : Nat) := signal x=v ∧ (alarm.fires x ↔ v≠0)

theorem marked.iff (x : Row) : marked x=true ↔ alarm.fires x := by
  rw [marked,decide_eq_true_eq,Four.Signed.alarm.iff]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.isLt⟩

theorem Report.absent {x : Row} (h : ¬alarm.fires x) : Report x 0 := by
  simp [Report,signal,marked.iff,h]

theorem Report.enabled {x : Row} {v : Nat} (r : Report x v) (h : v≠0) :
    alarm.fires x ∧ flags x=v := by
  have a := r.2.mpr h
  exact ⟨a,by simpa only [signal,if_pos ((marked.iff _).mpr a)] using r.1⟩

theorem alarm_word {x : Row} {q : Nat} (h : Strip x 0 q) :
    alarm.fires x ↔ q%512=167 := by
  have a (i : Nat) : x i=q.testBit i := by simpa only [Int.zero_add] using h i
  rw [Four.Signed.alarm.iff,show 512=2^9 by decide]
  constructor
  · intro b
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i<9
    · rw [decide_eq_true hi,Bool.true_and,← a,b i hi]
    rw [decide_eq_false hi,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show 167<2^9 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro e i hi
  rw [a,← e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem flag_word {x : Row} {q : Nat} (h : Strip x 0 q) :
    flags x=3-(q >>> 9)%4 := by
  let z := q >>> 9
  have a : x 9=z.testBit 0 := h 9
  have b : x 10=z.testBit 1 := h 10
  change flags x=3-z%4
  rw [flags,a,b,Nat.testBit_succ,Nat.testBit_zero,Nat.testBit_zero]
  split <;> split <;> simp_all only [decide_eq_true_eq] <;> omega

/-- A single literal word recognizes simultaneous assertions. -/
def both : Detector :=
  ⟨0,[true,true,true,false,false,true,false,true,false,false,false],by decide⟩

theorem both.iff (x : Row) : both.fires x ↔ alarm.fires x ∧ x 9=false ∧ x 10=false := by
  constructor
  · intro h
    refine ⟨?_,h ⟨9,by decide⟩,h ⟨10,by decide⟩⟩
    intro i
    have e : ∀ k : Fin alarm.pattern.length, both.pattern.get ⟨k.val, by
        have := k.isLt;change k.val<9 at this;change k.val<11;omega⟩=alarm.pattern.get k :=
      by decide
    exact (h _).trans (e i)
  rintro ⟨h,a,b⟩ i
  have hi : i.val<11 := i.isLt
  by_cases l : i.val<9
  · have e : ∀ k : Fin 9, alarm.pattern.get k=both.pattern.get ⟨k.val, by
        exact Nat.lt_trans k.isLt (show 9<11 by decide)⟩ := by decide
    exact (h ⟨i.val,l⟩).trans (e ⟨i.val,l⟩)
  rcases show i.val=9 ∨ i.val=10 by omega with l|l
  · rw [show i=⟨9,by decide⟩ by apply Fin.ext;exact l]
    exact a
  rw [show i=⟨10,by decide⟩ by apply Fin.ext;exact l]
  exact b

theorem both.signal (x : Row) : both.fires x ↔ signal x=3 := by
  rw [both.iff,Double.signal,← marked.iff]
  by_cases h : marked x=true <;> cases a : x 9 <;> cases b : x 10 <;> simp [flags,h,a,b]

theorem gate {x : Row} (h : alarm.fires x) :
    step x 9=(x 9 || x 10) ∧ (step x 9=false ↔ both.fires x) := by
  have e : x 8=false := (Four.Signed.alarm.iff x).mp h 8 (by decide)
  have g : step x 9=(x 9 || x 10) := by
    change (x 8 ^^ (x 9 || x 10))=_
    simp [e]
  exact ⟨g,by rw [g,both.iff];simp [h]⟩

theorem gate_edit {x : Row} (h : alarm.fires x) :
    (step (Switch.flip x 9) 9≠step x 9 ↔ x 10=false) ∧
    (step (Switch.flip x 10) 9≠step x 9 ↔ x 9=false) := by
  have e : x 8=false := (Four.Signed.alarm.iff x).mp h 8 (by decide)
  change ((Switch.flip x 9 8 ^^ (Switch.flip x 9 9 || Switch.flip x 9 10))≠_ ↔ _) ∧
    ((Switch.flip x 10 8 ^^ (Switch.flip x 10 9 || Switch.flip x 10 10))≠_ ↔ _)
  rw [(gate h).1]
  cases a : x 9 <;> cases b : x 10 <;> simp [Switch.flip,e,a,b]

/-- The clock prevents any future match after an enabled seed. -/
theorem seed.silent {w : Nat} (h : alarm.fires (seed w)) {t : Nat} (p : 0<t) :
    ¬alarm.fires (run (seed w) t) := by
  have f := (Four.Signed.alarm.iff _).mp h
  have a : w.testBit 0=true := (seed.low w 0).symm.trans (f 0 (by decide))
  have b : w.testBit 1=true := (seed.low w 1).symm.trans (f 1 (by decide))
  have ready : Quick.Ready w := by simp [Quick.Ready,a,b]
  obtain ⟨n,u,lo,hi,rfl⟩ : ∃ n u : Nat, 0<u ∧ u≤10 ∧ t=10*n+u :=
    ⟨(t-1)/10,(t-1)%10+1,by omega,by omega,by omega⟩
  have c : (Quick.Decade.round w n).testBit 0=true ∧
      (Quick.Decade.round w n).testBit 1=true := by
    cases n with
    | zero => exact ⟨a,b⟩
    | succ n =>
      have g := Quick.Decade.claim (Quick.Decade.stable ready n)
      exact ⟨g.2.1,g.2.2.1⟩
  intro r
  apply Four.Signed.Marker.absent c.1 c.2 lo hi
  intro i hi'
  have e := (Four.Signed.alarm.iff _).mp r i hi'
  rw [show run (seed w) (10*n+u) i=run (Quick.Decade.row w) (10*n+u) (↑i+1)
    from Switch.translate _ _ _ _,Quick.Decade.phase ready n u hi,show (i:Int)+1=1+i by omega,
    Quick.Decade.east] at e
  exact e

end Rule30.Double
