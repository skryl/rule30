import Rule30.QuickJumpClock

/-!
The report extends the selected instruction leftwards by 24 cells.
Those extra cells force four successive low clock ticks separated by
eight, starting six ticks after the report. They therefore distinguish
the report from every other tick, including the infinite ten-tick run.
-/
namespace Rule30.Quick.Seven.Jump
open Return (Safe)
open Dispatch

def stamp (b : Bool) (i : Fin 39) :=
  if i.val<31 then Quick.wall 9 (30-i.val)
  else (if b then (120:Nat) else 28).testBit (i.val-31)

def detector (b : Bool) : Detector :=
  ⟨-30,List.ofFn (stamp b), by simp⟩

def West (z : Row) := ∀ j : Fin 31, z (-↑j.val)=Quick.wall 9 j.val

def East (z : Row) (b : Bool) := ∀ i : Fin 8,
  z (1+↑i.val)=(if b then (120:Nat) else 28).testBit i.val

theorem fires {z : Row} {b : Bool} : (detector b).fires z ↔ West z ∧ East z b := by
  unfold Detector.fires detector
  simp only [List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  change (∀ i : Fin 39, z (-30+↑i.val)=stamp b i) ↔ _
  constructor
  · intro h
    constructor
    · intro j
      have a := h ⟨30-j.val,by omega⟩
      simp only [stamp,if_pos (show 30-j.val<31 by omega),
        show (-30:Int)+↑(30-j.val) = -↑j.val by omega,
        show 30-(30-j.val)=j.val by omega] at a
      exact a
    · intro j
      have a := h ⟨31+j.val,by omega⟩
      simp only [stamp,if_neg (show ¬31+j.val<31 by omega),
        show (-30:Int)+↑(31+j.val) = 1+↑j.val by omega,
        show 31+j.val-31=j.val by omega] at a
      exact a
  rintro ⟨w,e⟩ i
  unfold stamp
  split
  · rw [show (-30:Int)+↑i.val = -↑(30-i.val) by omega]
    exact w ⟨_,by omega⟩
  rw [show (-30:Int)+↑i.val=1+↑(i.val-31) by omega]
  exact e ⟨_,by omega⟩

theorem absent {z : Row} (h : Clear z) (b : Bool) : ¬(detector b).fires z :=
  fun m => h b (fires.mp m).2

private theorem token_east {z : Row} {b : Bool} (h : (Feed.token b).fires z) : East z b := by
  have e : ∀ c : Bool, ∀ i : Fin 8, (Feed.token c).pattern.get
      ⟨i.val+7,by change _<15;omega⟩=(if c then (120:Nat) else 28).testBit i.val := by
    decide +kernel
  intro i
  rw [←e,show (1:Int)+↑i.val=(Feed.token b).start+↑(i.val+7) by change _= -6+_;omega]
  exact h ⟨i.val+7,by change _<15;omega⟩

variable {x : Nat} {b : Bool}

private theorem selected (h : Safe x) (u : Feed.First (Return.start x) 5 b) :
    West (run (start x) 5) ∧ East (run (start x) 5) b := by
  constructor
  · intro i
    rw [window h 30 5 (by decide) _ (by omega),Feed.Relay.drive h,left _ _ (by omega)]
    simp
  intro i
  rw [window h 0 5 (by decide) _ (by omega)]
  exact token_east u.token i

private theorem forced (h : Safe x) {t : Nat} (z : West (run (start x) t))
    (q : West (run (start x) 5)) (d : Nat) (i : Int) (lo : -30+↑d≤i) (hi : i≤0) :
    run (start x) (t+d) i=run (start x) (5+d) i := by
  induction d generalizing i with
  | zero =>
    have a := (z ⟨(-i).toNat,by omega⟩).trans (q ⟨(-i).toNat,by omega⟩).symm
    dsimp only at a
    rw [show -↑(-i).toNat=i by omega] at a
    exact a
  | succ d ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc 5,run,run,step,step,
      ih (i-1) (by omega) (by omega),ih i (by omega) hi]
    by_cases s : i=0
    · subst i
      cases e : run (start x) (5+d) 0 with
      | true => simp [localRule]
      | false =>
        rw [show (0:Int)+1=1 by decide,low h _ ((ih 0 (by omega) hi).trans e),low h _ e]
    rw [ih (i+1) (by omega) (by omega)]

private theorem unique (h : Safe x) {t : Nat} (z : West (run (start x) t))
    (q : West (run (start x) 5)) : t=5 := by
  have a : ∀ d, d≤30 → pattern (5+d)=false →
      (t+d<36 ∧ (t+d)%8=3) ∨ (36≤t+d ∧ (t+d-36)%10=9) := by
    intro d hd l
    have u := forced h z q d 0 (by omega) (by omega)
    rw [timing h,timing h,l,pattern] at u
    split at u <;> simp at u <;> omega
  have i := a 6 (by decide) (by decide)
  have j := a 22 (by decide) (by decide)
  have k := a 30 (by decide) (by decide)
  omega

theorem report (h : Safe x) (u : Feed.First (Return.start x) 5 b) (t : Nat) (w : Bool) :
    (detector w).fires (run (start x) t) ↔ t=5 ∧ w=b := by
  rw [fires]
  obtain ⟨a,c⟩ := selected h u
  constructor
  · rintro ⟨l,r⟩
    have p := unique h l a
    subst t
    refine ⟨rfl,?_⟩
    have e := (r 2).symm.trans (c 2)
    cases w <;> cases b <;> first | rfl | contradiction
  rintro ⟨rfl,rfl⟩
  exact ⟨a,c⟩

end Rule30.Quick.Seven.Jump
