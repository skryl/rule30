import Rule30.CompassQueueFlareReelHeads

/-! A simultaneous intervention between the two passes changes exactly the generated data vector. The same physical detector and same decoder then observe the whole continuation. The reference trajectory has no interventions when the vector is loaded at initialization. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t r p : Nat} {b : Bool}

theorem ordered {n : Nat} (h : 0<n) (j : Nat) :
    instant n j<instant n (j+1) := by
  have e : n≤width n := by
    have z := Nat.mul_le_mul_right n (by omega : 1≤2*n+1)
    simpa [width,gap] using z
  unfold instant contact clockAt due date
  by_cases k : j%2=0
  · simp only [decide_eq_false (by omega : ¬j%2=1),decide_eq_true (by omega : (j+1)%2=1),
      Bool.false_eq_true,if_true,if_false]
    split <;> split <;> omega
  simp only [decide_eq_true (by omega : j%2=1),decide_eq_false (by omega : ¬(j+1)%2=1),
    Bool.false_eq_true,if_true,if_false]
  split <;> split <;> omega

theorem same_stream (h : 2*r≤j) : stream v r j=source v j := by
  rw [stream,stage,if_neg (by omega)]

theorem step (u : r<2*v.length) (l : allowed v (j+1)) (a : j+1≠2*r) :
    Spool.Next (reader (path v r) v.length j) (reader (path v r) v.length (j+1)) := by
  rw [physical u (l.imp_left (by omega)),physical u l]
  by_cases h : 2*r≤j
  · rw [same_stream h,same_stream (by omega),successor]
    exact ⟨nonempty (l.imp_left (by omega)),rfl⟩
  rw [stream,stream,stage,if_pos (by omega),stage,if_pos (by omega),successor]
  exact ⟨nonempty (.inl (by rw [blank,List.length_replicate];omega)),rfl⟩

theorem not_done (u : r<2*v.length) (l : active v j) :
    ¬CTS.halted (reader (path v r) v.length j) := by
  rw [physical u (l.imp_left (by omega))]
  by_cases h : 2*r≤j
  · rw [same_stream h];exact nonempty l
  rw [stream]
  exact nonempty (.inl (by rw [length];omega))

theorem exhaust (u : r<2*v.length) (e : true ∉ v) :
    First (fun j => CTS.halted (reader (path v r) v.length j)) (4*v.length) ∧
    First (double (signal v r)) (instant v.length (4*v.length)) := by
  rw [last]
  refine ⟨⟨?_,fun _ h => not_done u (.inl h)⟩,(sounded e r).first⟩
  dsimp only
  rw [physical u (.inl (Nat.le_refl _)),same_stream (by omega),finished e]
  rfl

theorem ongoing (u : r<2*v.length) (e : true ∈ v) (j : Nat) :
    ¬CTS.halted (reader (path v r) v.length j) ∧ ¬double (signal v r) j :=
  ⟨not_done u (.inr e),(quiet e (by omega : r≤2*v.length)).absent j⟩

theorem loaded (v : Word) (h : 0<v.length) :
    let x := path v v.length
    let j := 2*v.length
    CTS.next (reader x v.length (j-1))=low (written (blank v.length)) ∧
    reader x v.length j=low (written v) := by
  dsimp only
  have u : v.length<2*v.length := by omega
  rw [physical u (.inl (by omega)),physical u (.inl (by omega)),
    same_stream (Nat.le_refl _),generated,stream,stage,if_pos (by omega),
    ←successor,Nat.sub_add_cancel (by omega)]
  have e : (blank v.length).length=v.length := by simp [blank]
  exact ⟨by simpa only [e] using generated (blank v.length),rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
