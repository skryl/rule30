import Rule30.CompassQueueFlareReelSerialQueue

/-!
A single shared initial row at each width. One cell written at a time, then read twice and
used as a generated head. These controls are external. The stationary alarm remains
entirely independent of the observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t m k s p : Nat} {x : Int} {b : Bool}

theorem same_start (v : Word) : trajectory v 0=code.row (input (blank v.length)) := by
  rw [initial_row,trajectory]
  by_cases h : v.length=0
  · rw [h,timeline,run,h]
  rw [earlier (Nat.zero_le _) (by unfold dateAt loadTime;omega),timeline,run]

theorem control (l : i<v.length) :
    let t := dateAt v.length i
    let y := Rule30.step (trajectory v (t-1))
    let x := whereAt v.length i
    y x=false ∧ trajectory v t=(if v[i] then Copy.flip y x else y) ∧
    trajectory v t x=v[i] := by
  dsimp only
  have a : 0<dateAt v.length i := by unfold dateAt loadTime;omega
  have e : Rule30.step (trajectory v (dateAt v.length i-1))=
      timeline v i (dateAt v.length i) := by
    rw [trajectory,earlier (by omega : i≤v.length) (by omega)]
    cases i with
    | zero =>
      rw [timeline,timeline,←run,Nat.succ_eq_add_one,
        show dateAt v.length 0-1+1=dateAt v.length 0 by omega]
    | succ i =>
      have h : dateAt v.length i<dateAt v.length (i+1) := by unfold dateAt loadTime;omega
      rw [timeline,if_neg (by omega),timeline,if_neg (by omega),←run,Nat.succ_eq_add_one,
        show dateAt v.length (i+1)-1-dateAt v.length i+1=dateAt v.length (i+1)-dateAt v.length i by omega]
  rw [e]
  exact ⟨(edit l).2.1,(edit l).1,(edit l).2.2⟩

theorem windows (l : i<v.length) :
    let n := v.length
    let j := 2*(n+i)
    let t := dateAt n i
    instant n (j-1)<t ∧ instant n j=t+11 ∧ instant n (j+1)=t+22 ∧
    trajectory v (t+11) (whereAt n i+11)=(!v[i]) ∧
    trajectory v (t+22) (whereAt n i+22)=v[i] := by
  dsimp only
  have a : clockAt (v.length+i) false=dateAt v.length i+11 := rfl
  have c : clockAt (v.length+i) true=dateAt v.length i+22 := rfl
  have z := tapped l (by omega : v.length+i<2*v.length) false
  have y := tapped l (by omega : v.length+i<2*v.length) true
  dsimp only at z y
  rw [a,show spot v.length i (dateAt v.length i+11)=whereAt v.length i+11 by
    unfold whereAt spot;omega,decide_eq_true (Nat.le_refl _),Bool.true_and,Bool.not_false,
    Bool.xor_true] at z
  rw [c,show spot v.length i (dateAt v.length i+22)=whereAt v.length i+22 by
    unfold whereAt spot;omega,decide_eq_true (Nat.le_refl _),Bool.true_and,Bool.not_true,
    Bool.xor_false] at y
  refine ⟨?_,?_,?_,z,y⟩
  · rw [instant,contact,if_pos (by omega)]
    unfold dateAt loadTime clockAt
    split <;> omega
  · rw [instant,contact,if_pos (by omega),decide_eq_false (by omega),
      show 2*(v.length+i)/2=v.length+i by omega,a]
  rw [instant,contact,if_pos (by omega),decide_eq_true (by omega),
    show (2*(v.length+i)+1)/2=v.length+i by omega,c]

theorem used (l : i<v.length) :
    let k := 2*(v.length+i)+1
    let w := tail v i
    inspect v k=high (v[i]::w) ∧
    CTS.next (inspect v k)=low (if v[i] then w ++ [false,true] else w) := by
  dsimp only
  rw [(change l).2.2]
  refine ⟨rfl,?_⟩
  cases v[i]
  · exact (second_zero _).2
  exact (second_step _).2

theorem alarm (a : 0<v.length) :
    ((∃j,CTS.halted (inspect v j)) ↔ true ∉ v) ∧
    ((∃t,double (beat v) t) ↔ true ∉ v) := by
  constructor
  · constructor
    · rintro ⟨j,h⟩ e
      exact (productive a e j).1 h
    exact fun h => ⟨_,(exhausted a h).1.1⟩
  constructor
  · rintro ⟨t,h⟩ e
    exact (quiet e).absent t h
  exact fun h => ⟨_,(stopped h).1⟩

theorem ordinary (a : ∀i,i<k → t+1≠dateAt v.length i) :
    timeline v k (t+1)=Rule30.step (timeline v k t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have g := a k (by omega)
    rw [timeline,timeline]
    by_cases e : t+1<dateAt v.length k
    · rw [if_pos e,if_pos (by omega)]
      exact ih (fun i h => a i (by omega))
    rw [if_neg e,if_neg (by omega),show t+1-dateAt v.length k=t-dateAt v.length k+1 by omega,run]

theorem free (a : ∀i,∀h : i<v.length, v[i]=true → t+1≠dateAt v.length i) :
    trajectory v (t+1)=Rule30.step (trajectory v t) := by
  by_cases e : ∃i,i<v.length ∧ t+1=dateAt v.length i
  · obtain ⟨i,h,d⟩ := e
    have g : v[i]=false := by
      rw [←Bool.not_eq_true];exact fun z => a i h z d
    have p := (control h).2.1
    rw [←d,Nat.add_sub_cancel,g,if_neg (by decide)] at p
    exact p
  exact ordinary (fun i u z => e ⟨i,u,z⟩)

theorem unedited (a : 0<v.length) (l : allowed v (j+1))
    (g : ∀i,∀h : i<v.length, v[i]=true → j+1≠2*(v.length+i)) :
    Spool.Next (inspect v j) (inspect v (j+1)) := by
  by_cases e : ∃i,i<v.length ∧ j+1=2*(v.length+i)
  · obtain ⟨i,h,d⟩ := e
    have p : v[i]=false := by
      rw [←Bool.not_eq_true];exact fun z => g i h z d
    refine ⟨active a (l.imp_left (by omega)),?_⟩
    have z := change h
    dsimp only at z
    rw [←d,Nat.add_sub_cancel,p] at z
    exact z.1.trans z.2.1.symm
  exact regular a l (fun i h d => e ⟨i,h,d⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial
