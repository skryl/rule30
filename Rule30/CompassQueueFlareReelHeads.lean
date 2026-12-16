import Rule30.CompassQueueFlareReelReader

/-! Every nonempty contact exposes the actual head as a single raw cell. The pin depends only on width and command index, never on input values. After compaction the fixed site 9 supplies every productive head forever. -/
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

def site (n p : Nat) (b : Bool) : Int :=
  if p<n then spot n p (clockAt p b)
  else if p<2*n then if b then spot n (p-n) (clockAt p true) else 2
  else 9

def pin (n j : Nat) := site n (j/2) (decide (j%2=1))

theorem processed (v : Word) (r p : Nat) (h : p<v.length) :
    (stage v r p)[p]'(by rw [length];omega)=(decide (r≤p) && v[p]) := by
  by_cases e : p<r
  · simp [stage,e,show ¬r≤p by omega,blank]
  simp [stage,e,show r≤p by omega]

theorem initial_heads (h : p<v.length) (r : Nat) (b : Bool) :
    let z := stage v r p
    let w := if b then second z p else tape z p
    w.head?=some (path v r (contact v.length p b) (site v.length p b)) := by
  have e : p<(stage v r p).length := by rw [length];omega
  have q := read (r:=r) h (by omega : p<2*v.length) b
  rw [←processed v r p h] at q
  dsimp only
  rw [contact,if_pos (by omega : p<2*v.length),site,if_pos h,q,second,leading (Nat.le_of_lt e),
    (front e).1]
  cases b
  · simp
  rw [if_pos rfl,Bool.not_true,Bool.xor_false]
  split <;> rfl

theorem generated_heads (h : v.length≤p) (u : p<2*v.length) (r : Nat) (b : Bool) :
    let z := stage v r p
    let w := if b then second z p else tape z p
    w.head?=some (path v r (contact v.length p b) (site v.length p b)) := by
  have e : p-v.length<(stage v r p).length := by rw [length];omega
  have g : (stage v r p)[p-v.length]'e=(decide (r≤p) && v[p-v.length]'(by omega)) := by
    by_cases a : p<r
    · simp [stage,a,show ¬r≤p by omega,blank]
    simp [stage,a,show r≤p by omega]
  have d : ¬p<(stage v r p).length := by rw [length];omega
  dsimp only
  rw [contact,if_pos u,site,if_neg (by omega : ¬p<v.length),if_pos u]
  simp only [second,decide_eq_false d,Bool.false_and,Bool.false_eq_true,if_false]
  rw [
    tape,if_neg d,show p-(stage v r p).length=p-v.length by rw [length],(back e).1]
  cases b
  · have a := synchronous u false r
    rw [signal] at a
    rw [if_neg (by decide),if_neg (by decide),a]
    rfl
  rw [if_pos rfl,if_pos rfl,read (by omega) u true,g]
  simp

theorem late_heads (h : 2*v.length≤p) (a : true ∈ v) (u : r≤2*v.length) (b : Bool) :
    let z := stage v r p
    let w := if b then second z p else tape z p
    w.head?=some (path v r (contact v.length p b) (site v.length p b)) := by
  have g := List.count_pos_iff.mpr a
  obtain ⟨m,e⟩ : ∃m,v.count true=m+1 := ⟨v.count true-1,by omega⟩
  dsimp only
  rw [site,if_neg (by omega : ¬p<v.length),if_neg (by omega : ¬p<2*v.length),(raw_end a u h b).2,stage,if_neg (by omega : ¬p<r),
    final h,stable h,e,live]
  cases b <;> rfl

theorem raw_head (u : r<2*v.length) (a : active v j) :
    (reader (path v r) v.length j).tape.head?=
      some (path v r (instant v.length j) (pin v.length j)) := by
  let p := j/2
  let b := decide (j%2=1)
  have g : (if b then second (stage v r p) p else tape (stage v r p) p).head?=
      some (path v r (contact v.length p b) (site v.length p b)) := by
    by_cases h : p<v.length
    · exact initial_heads h r b
    by_cases l : p<2*v.length
    · exact generated_heads (by omega) l r b
    exact late_heads (by omega) (a.resolve_left (by unfold p at *;omega)) (by omega) b
  have d : allowed (stage v r p) j := by
    by_cases l : p<2*v.length
    · exact .inl (by rw [length];unfold p at *;omega)
    rw [stage,if_neg (by omega)]
    exact a.imp_left (by omega)
  rw [physical u (a.imp_left (by omega)),stream,unpack d,view]
  by_cases e : j%2=0
  · rw [if_pos e]
    rw [if_neg (by unfold b;simp;omega)] at g
    exact g
  rw [if_neg e]
  rw [if_pos (by unfold b;simp;omega)] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
