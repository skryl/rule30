import Rule30.QueueDialBranchHead

/-!
One moving alarm for the entire eight-input family. The same
75 physical positions are tested from tick zero. A diagnostic
edit of any of the four taps never changes the clock pulse.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
open Vote (Bits)
open Ruler (frame)
def edit (x : Row) (a b c d : Bool) : Row := fun i =>
  if i=18 then a else if i=24 then b else if i=34 then c else if i=35 then d else x i

theorem localTest {x y : Row} (h : ∀i:Int,1≤i → i≤75 → i≠18 → i≠24 → i≠34 → i≠35 →
    x i=y i) : strobe x=strobe y := by
  have a : Solo.low x=Solo.low y := by
    simp only [Solo.low,Solo.pack]
    rw [h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have f : guard x=guard y := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [guard,test,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
    have u (i : Nat) (g : i∈cells) :
        Solo.view x (Common.pin+↑i)=Solo.view y (Common.pin+↑i) := by
      have e : i≠16 := by simpa using (List.mem_filter.mp g).2
      have z := List.mem_filter.mp (List.mem_filter.mp g).1
      have k := List.mem_range.mp z.1
      have r : i≠0 ∧ i≠6 ∧ i≠17 := by simpa [Common.reserved,and_assoc] using z.2
      unfold Solo.view Tall.base
      apply h <;> omega
    have r (i : Nat) (k : i<13) : x (5+↑i)=y (5+↑i) :=
      h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    constructor
    · rintro ⟨b,c⟩
      exact ⟨fun i g => (u i g).symm.trans (b i g),fun i g => (r i g).symm.trans (c i g)⟩
    rintro ⟨b,c⟩
    exact ⟨fun i g => (u i g).trans (b i g),fun i g => (r i g).trans (c i g)⟩
  rw [strobe,strobe,f,a]

variable (v : Bits)

theorem replaced (a b c d : Bool) :
    let x := frame (Solo.row v) (date v)
    strobe (edit x a b c d)=true ∧ alarm (edit x a b c d)=((a && b) ^^ c) := by
  intro x
  have q : strobe (edit x a b c d)=strobe x := by
    apply localTest
    intro i _ _ h g p r
    rw [edit,if_neg h,if_neg g,if_neg p,if_neg r]
  have h : strobe (edit x a b c d)=true := q.trans (first v).1
  exact ⟨h,by rw [alarm,h,Bool.true_and];simp [result,edit]⟩

theorem suffix :
    let s := (Tri.state v (command v)).tape
    s[14-(command v+1)]?=some (!v.b) ∧ s[17-(command v+1)]?=some (!v.a) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem physical :
    let x := Solo.encoding.row (Tri.tape v)
    x=(Solo.clock v).x ∧ Binary.Loaded (Solo.clock v) Tri.machine ∧
    (∀t,strobe (frame x t)=true ↔ t%Common.cycle=date v) ∧
    ((∃t,alarm (frame x t)=true) ↔ Halts CTS.next CTS.halted (Tri.start v)) := by
  dsimp only
  rw [Solo.placed]
  exact ⟨(Solo.fixed v).1.symm,Solo.loaded v,select v,reports v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
