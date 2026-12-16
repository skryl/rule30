import Rule30.CompassQueueFlareReelFullFrame

/-! A complete simultaneous bank. Reading the two-cell words in source order and dropping those that start high yields exactly the first generated tape. Altering one source symbol alters at most its one physical input site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def gather (read : Nat → Word) (i : Nat) : Nat → Word
  | 0 => []
  | n+1 => read i ++ gather read (i+1) n

def bank (x : Row) (n t : Nat) :=
  gather (fun i => selectedWord (rawPair x n i t)) 0 n

variable {v w : Word} {n i j t : Nat}

theorem ordered_words (read : Nat → Word) (v : Word) (i : Nat)
    (h : ∀k,∀l : k<v.length, read (i+k)=(if v[k] then [false,label (i+k)] else [])) :
    gather read i v.length=output (label i) v := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    have p : label (i+1)=(!label i) := by
      unfold label
      by_cases e : i%2=1
      · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega)];rfl
    have e := h 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at e
    have g : ∀k,∀l : k<v.length,
        read (i+1+k)=(if v[k] then [false,label (i+1+k)] else []) := by
      intro k l
      have r := h (k+1) (by simpa using l)
      rw [show i+1+k=i+(k+1) by omega]
      exact r
    rw [List.length_cons,gather,e,ih _ g,p]
    cases b <;> rfl

theorem queue (a : 0<j) (l : j≤4*v.length) :
    let t := tick v.length j
    bank (run (layout v) t) v.length t=fresh v := by
  dsimp only
  rw [bank]
  have g := ordered_words (fun i => selectedWord (rawPair
    (run (layout v) (tick v.length j)) v.length i (tick v.length j))) v 0
  apply g
  intro k h
  rw [Nat.zero_add]
  exact (record_at h a l).2.2

theorem waiting (h : 0<v.length) :
    let t := tick v.length v.length
    bank (run (code.row v) t) v.length t=(atStep v v.length).tape := by
  dsimp only
  rw [encoded,queue h (by omega),first_pass,state]
  split <;> rfl

theorem unchanged (h : v.length=w.length) (i : Nat)
    (e : ∀k,∀l : k<v.length, k≠i → v[k]=w[k]'(by omega)) (x : Int)
    (g : x≠port v.length i) : code.row v x=code.row w x := by
  have f : selected v x=selected w x := by
    rw [Bool.eq_iff_iff,selection,selection]
    constructor
    · rintro ⟨⟨k,l⟩,a,b⟩
      have d : k≠i := by rintro rfl;exact g b
      refine ⟨⟨k,by omega⟩,?_,?_⟩
      · dsimp only;rw [←e k l d];exact a
      simpa only [←h] using b
    rintro ⟨⟨k,l⟩,a,b⟩
    have d : k≠i := by
      rintro rfl
      apply g
      rw [h];exact b
    refine ⟨⟨k,by omega⟩,?_,?_⟩
    · dsimp only;rw [e k (by omega) d];exact a
    dsimp only;rw [h];exact b
  rw [encoded,encoded,layout,layout,h,reservoir,reservoir,f]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
