import Rule30.CompassQueueFlareReelLayout

/-! The leftmost high slot creates a stationary shield, regardless of the rest of the chosen vector. At a later loading time the shield can form while the eastern pulse is already in flight. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t r : Nat} {x : Int}

def Earliest (v : Word) (i : Nat) :=
  (∃ l : i<v.length,v[i]=true) ∧ ∀j : Fin v.length,v[j.val]=true → i≤j.val

def wall (n i r : Nat) := spot n i (loadTime r)-11

theorem first (h : true ∈ v) : ∃i,Earliest v i := by
  induction v with
  | nil => cases h
  | cons b v ih =>
    cases b
    · obtain ⟨i,⟨l,g⟩,f⟩ := ih (by simpa using h)
      refine ⟨i+1,⟨by simp [l],g⟩,?_⟩
      rintro ⟨j,d⟩ p
      cases j with
      | zero => cases p
      | succ j =>
        have q := f ⟨j,by simpa using d⟩ p
        dsimp only at q ⊢
        omega
    exact ⟨0,⟨by simp,rfl⟩,fun _ _ => Nat.zero_le _⟩

theorem only (e : Earliest v i) (a : x<spot v.length i t+4) :
    selected v t x=decide (x=spot v.length i t) := by
  rw [Bool.eq_iff_iff,selection,decide_eq_true_eq]
  constructor
  · rintro ⟨j,p,rfl⟩
    rcases Nat.eq_or_lt_of_le (e.2 j p) with u|u
    · rw [u]
    have := spacing u v.length
    unfold spot at a;omega
  obtain ⟨l,p⟩ := e.1
  exact fun h => ⟨⟨i,l⟩,p,h⟩

theorem panel (e : Earliest v i) (u : r≤2*v.length) (a : x<15) :
    slide (begin v r) (wall v.length i r) x =
      (if x=11 then true else bit (12+x)) := by
  have g := margin e.1.choose
  have q : x+wall v.length i r+↑(loadTime r)<edge v.length := by
    unfold wall spot loadTime;unfold range at g;omega
  rw [slide,begin,inject,only e (by unfold wall;omega),clear q,Mill.Socket.orbit,
    same (j:=12+x) (by unfold wall spot slot loadTime;omega)]
  simp only [decide_eq_true_eq,show x+wall v.length i r=spot v.length i (loadTime r) ↔ x=11 by unfold wall;omega]
  by_cases w : x=11
  · subst x;decide
  simp [w]

theorem protect (e : Earliest v i) (u : r≤2*v.length) :
    Cut.Locked (slide (begin v r) (wall v.length i r)) 0 := by
  constructor
  · intro x l
    rw [panel e u (by omega),if_neg (by omega)]
    congr 1;omega
  have p : word (slide (begin v r) (wall v.length i r)) 6 9=176 := by
    have table : ∀ j : Fin 9, (176:Nat).testBit j.val=
        (if (6:Int)+↑j.val=11 then true else bit (12+(6+↑j.val))) := by decide +kernel
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases y : j<9
    · rw [word_bit _ _ y,panel e u (by omega)]
      exact (table ⟨j,y⟩).symm
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega : 9≤j))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 176<2^9)
        (Nat.pow_le_pow_right (by decide) (by omega : 9≤j)))]
  rw [p];decide

theorem west (h : true ∈ v) (u : r≤2*v.length) (t : Nat) (l : x≤117) :
    path v r t x=bit (38+x+39*↑t) := by
  obtain ⟨i,e⟩ := first h
  rw [path]
  split
  · have g := margin e.1.choose
    rw [clear (by unfold range slot at g;unfold loadTime at *;omega),Mill.Socket.orbit]
  have a := (protect e u).keep (by decide) (t-loadTime r)
  have z := a.1 (x-wall v.length i r) (by unfold wall spot slot;omega)
  rw [slideRun,slide,Int.sub_add_cancel] at z
  rw [z]
  exact same (by unfold wall spot slot loadTime at *;omega)

theorem quiet (h : true ∈ v) (u : r≤2*v.length) : Quiet (signal v r) :=
  fun t => west h u t (by decide)

theorem sounded (h : true ∉ v) (r : Nat) : Hit (signal v r) (due v.length) := by
  have e : signal v r=trace (ground v.length) 2 := by
    funext t
    rw [signal,empty_path h];rfl
  rw [e]
  exact Drift.Scan.signal _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
