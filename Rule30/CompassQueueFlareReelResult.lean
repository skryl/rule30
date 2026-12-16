import Rule30.CompassQueueFlareReelCode

/-! The autonomous alarm and calibrated observations apply to all complementary pairs independently. On another run, starting with all 10, one controlled load may set an arbitrary suffix of already generated pairs at once. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t r d : Nat}

theorem autonomous (h : 0<v.length) :
    let f := run (code.row (input v))
    let j := 4*v.length
    (∀ k,allowed v k → reader f v.length k=source v k) ∧
    (∀ k,active v k → (source v k).tape.head?=
      some (f (instant v.length k) (pin v.length k))) ∧
    (true ∉ v → First (fun k => CTS.halted (reader f v.length k)) j ∧
      First (double (fun t => f t 2)) (instant v.length j)) ∧
    (true ∈ v → ∀ k,¬CTS.halted (reader f v.length k) ∧ ¬double (fun t => f t 2) k) := by
  dsimp only
  refine ⟨fun _ l => matched h l,?_,?_,?_⟩
  · intro k l
    rw [←matched h (l.imp_left (by omega) : allowed v k),ordinary]
    exact raw_head (by omega) l
  · rw [ordinary]
    exact fun g => exhaust (by omega) g
  rw [ordinary]
  exact fun g => ongoing (by omega) g

theorem initial_row (v : Word) : code.row (input (blank v.length))=ground v.length := by
  rw [encoded,begin,absent (by simp [blank]),show loadTime 0=0 by decide,run]
  simp [blank]

theorem changes (v : Word) (r t : Nat) :
    let base := code.row (input (blank v.length))
    let u := loadTime r
    path v r t=if t<u then run base t else
      run (inject v u (run base u)) (t-u) := by
  dsimp only
  rw [initial_row];rfl

theorem suffix (v : Word) (d : Nat) (l : d<v.length) (z : true ∉ v.take d) :
    source v (2*(v.length+d))=low (written (v.drop d)) := by
  rw [even (.inl (by omega)),later,pass,emitted,List.count_eq_zero.mpr z,
    live,List.append_nil]

theorem intervention (v : Word) (d : Nat) (l : d<v.length) (z : true ∉ v.take d) :
    let r := v.length+d
    let t := loadTime r
    let f := path v r
    let j := 2*r
    instant v.length (j-1)<t ∧ t<instant v.length j ∧
    CTS.next (reader f v.length (j-1))=low (written ((blank v.length).drop d)) ∧
    reader f v.length j=low (written (v.drop d)) ∧
    (∀ i,∀ h : i<v.length, f t (spot v.length i t)=v[i]) ∧
    (∀ k,allowed v (k+1) → k+1≠j →
      Spool.Next (reader f v.length k) (reader f v.length (k+1))) := by
  dsimp only
  have u : v.length+d<2*v.length := by omega
  have a : (blank v.length).length=v.length := by simp [blank]
  refine ⟨?_,?_,?_,?_,fun _ h => (at_write h (by omega : v.length+d≤2*v.length)).2,
    fun _ g x => step u g x⟩
  · rw [instant,contact,if_pos (by omega)];unfold clockAt loadTime;split <;> omega
  · rw [instant,contact,if_pos (by omega)];unfold clockAt loadTime;split <;> omega
  · rw [physical u (.inl (by omega)),stream,stage,if_pos (by omega),←successor,
      Nat.sub_add_cancel (by omega)]
    have b : true ∉ (blank v.length).take d := fun h =>
      (by simp [blank] : true ∉ blank v.length) (List.mem_of_mem_take h)
    simpa only [a] using suffix (blank v.length) d (by omega) b
  rw [physical u (.inl (by omega)),same_stream (Nat.le_refl _),suffix v d l z]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
