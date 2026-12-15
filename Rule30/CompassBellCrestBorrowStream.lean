import Rule30.CompassBellCrestBorrowControl

/-!
Realize an arbitrary finite sequence of generated *unmarked*
heads. Its final bit then controls arbitrarily many successive
generated heads, each individually necessary if it is high.
All samples are taken on the same unedited orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Register (detector)
open Pulse (Word)

theorem fits (w : Word) : Buffer.value w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [Buffer.value,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

def stream (w : Word) (k : Nat) : Input where
  h := w.length+k+1
  m := Buffer.value (w.map Bool.not)
  n := Buffer.value w
  left := by
    have z := fits (w.map Bool.not)
    rw [List.length_map] at z
    exact Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) (by omega))
  right := Nat.le_trans (Nat.le_of_lt (fits w)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem place (w : Word) {i : Nat} (l : i<w.length) :
    Buffer.value w/2^i%2=w[i].toNat := by
  induction w generalizing i with
  | nil => simp at l
  | cons b w ih =>
    rw [Buffer.value]
    cases i with
    | zero => cases b <;> simp <;> omega
    | succ i =>
      rw [Nat.pow_succ',←Nat.div_div_eq_div_mul,
        show (b.toNat+2*Buffer.value w)/2=Buffer.value w by cases b <;> simp <;> omega,
        ih (by simp at l;omega)]
      rfl

variable {w : Word} {i k : Nat}

theorem written (l : i<w.length) (k : Nat) :
    carry (stream w k) (i+1)=w[i] := by
  have q := place (w.map Bool.not) (i:=i) (by rw [List.length_map];exact l)
  rw [List.getElem_map] at q
  rw [carry,instruction,digit]
  change (Buffer.order (decide (Buffer.value w/2^i%2=1),
    decide (Buffer.value (w.map Bool.not)/2^i%2=1))).next _=_
  rw [q,place w l]
  cases w[i] <;> cases carry (stream w k) i <;> rfl

theorem displayed (l : i<w.length) (k : Nat) :
    let a := stream w k
    a.Ready (visit a (i+1)) ∧ (a.atStep (visit a (i+1))).phase≠target.mark ∧
    (a.atStep (visit a (i+1))).tape.head?=some w[i] ∧ tap a (i+1)=w[i] := by
  dsimp only
  have p : i+1<(stream w k).h := by change i+1<w.length+k+1;omega
  obtain ⟨b,c⟩ := passes p
  rw [sampled p,value p,written l]
  exact ⟨b,c,rfl,rfl⟩

theorem done (w : Word) (k : Nat) (l : w.length≤i) :
    up (stream w k) i=0 ∧ down (stream w k) i=0 := by
  have g := fits (w.map Bool.not)
  rw [List.length_map] at g
  have p : 2^w.length≤2^i := Nat.pow_le_pow_right (by decide) l
  exact ⟨Nat.div_eq_of_lt (Nat.lt_of_lt_of_le g p),
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (fits w) p)⟩

theorem stable (w : Word) (k : Nat) (l : w.length≤i) :
    carry (stream w k) i=carry (stream w k) w.length := by
  induction i with
  | zero => rw [show w.length=0 by omega]
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le l with u|e
    · obtain ⟨g,p⟩ := done w k (show w.length≤i by omega)
      rw [carry,instruction,g,p,ih (by omega)]
      cases carry (stream w k) w.length <;> rfl
    rw [e]

theorem controlsAll (v : Word) (b : Bool) (k i : Nat)
    (l : v.length<i) (u : i≤v.length+1+k) :
    let a := stream (v++[b]) k
    (a.atStep (visit a i)).tape.head?=some b ∧ tap a i=b ∧
    (detector.eventually (scene a (visit a i)) ↔ b=true) ∧
    ¬detector.eventually (cleared a i) := by
  let a := stream (v++[b]) k
  have g : (v++[b]).length=v.length+1 := by simp
  have q : i<a.h := by change i<(v++[b]).length+k+1;omega
  obtain ⟨f,r⟩ := done (v++[b]) k (show (v++[b]).length≤i by omega)
  have d : tap a i=b := by
    rw [value q,stable _ _ (by omega),g,written (by omega)]
    simp
  have p := strict a (prefinal q)
  rw [tickAt] at p
  have e : ∃t,tick a (visit a i)+t=time a.h := ⟨time a.h-tick a (visit a i),by omega⟩
  dsimp only [a] at q d e
  refine ⟨by rw [sampled q,d],d,?_,?_⟩ <;>
    simp only [Detector.eventually,original q,altered q,d,f,r,exists_and_right,e,true_and]
  · cases b <;> decide
  decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
