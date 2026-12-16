import Rule30.QueueDialSoloClock

/-!
One moving alarm for the entire eight-input family. The same
75 physical positions are tested from tick zero. A diagnostic
edit of the voting cells never changes the clock pulse.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
open Vote (Bits)
open Ruler (frame)
open Tower.Sentry.Canal (wall wall_read)

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i:Fin 75 => (raw (Tri.extract w)).testBit i.val

def edit (x : Row) (v : Bits) : Row := fun i =>
  if i=18 then !v.a else if i=24 then !v.b else if i=35 then v.c else x i

theorem localTest {x y : Row} (h : ∀i:Int,1≤i → i≤75 → i≠18 → i≠24 → i≠35 →
    x i=y i) : strobe x=strobe y := by
  have a : low x=low y := by
    simp only [low,pack]
    rw [h _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have f : guard x=guard y := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [guard,Common.test,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
    have u (i : Nat) (g : i∈Common.guardCells) :
        view x (Common.pin+↑i)=view y (Common.pin+↑i) := by
      have z := List.mem_filter.mp g
      have k := List.mem_range.mp z.1
      have r : i≠0 ∧ i≠6 ∧ i≠17 := by simpa [Common.reserved,and_assoc] using z.2
      unfold view Tall.base
      apply h <;> omega
    have r (i : Nat) (k : i<13) : x (5+↑i)=y (5+↑i) :=
      h _ (by omega) (by omega) (by omega) (by omega) (by omega)
    constructor
    · rintro ⟨b,c⟩
      exact ⟨fun i g => (u i g).symm.trans (b i g),fun i g => (r i g).symm.trans (c i g)⟩
    rintro ⟨b,c⟩
    exact ⟨fun i g => (u i g).trans (b i g),fun i g => (r i g).trans (c i g)⟩
  rw [strobe,strobe,f,a]

variable (v w : Bits)

theorem replaced :
    let x := frame (row v) (date v)
    strobe (edit x w)=true ∧ alarm (edit x w)=w.result := by
  intro x
  have q : strobe (edit x w)=strobe x := by
    apply localTest
    intro i _ _ h g p
    rw [edit,if_neg h,if_neg g,if_neg p]
  have h : strobe (edit x w)=true := q.trans (first v).1
  exact ⟨h,by rw [alarm,h,Bool.true_and,show read (edit x w)=w by simp [read,edit]]⟩

theorem placed : encoding.row (Tri.tape v)=row v := by
  funext i
  rw [Encoding.row]
  simp only [encoding,Tri.recovered,encoded]
  split
  · rw [wall_read]
    have q := west v (1-i-1).toNat
    rw [show (0:Int)-↑(1-i-1).toNat=i by omega] at q
    exact q.symm
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [encoded,←installed v,show 1+↑(i-1).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn] at h
  have g := installed v (i-1).toNat
  rw [show 1+↑(i-1).toNat=i by omega,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (width v).1 (Nat.pow_le_pow_right (by decide) (by omega)))] at g
  simp [Period.read,g]

theorem physical :
    let x := encoding.row (Tri.tape v)
    x=(clock v).x ∧ Binary.Loaded (clock v) Tri.machine ∧
    (∀t,strobe (frame x t)=true ↔ t%Common.cycle=date v) ∧
    ((∃t,alarm (frame x t)=true) ↔ Halts CTS.next CTS.halted (Tri.start v)) := by
  dsimp only
  rw [placed]
  exact ⟨(fixed v).1.symm,loaded v,select v,reports v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
