import Rule30.TwoFeedbackParityInput

/-!
Moving a fixed detector beyond a finite mixed control tape. A long
uniform clock suffix keeps the whole early detector cone in a strip
matching the recurrent background. Its far end is the alternating
wall. The bound here is conservative and depends only on tape length.
-/
namespace Rule30.Two.Feedback.Pad
open Recurrent Recurrent.Line Wall Routing.Op

abbrev Letters := List Instruction

def load : Letters → Row → Row
  | [],y => y
  | q::qs,y => control q (load qs y)

def width (n d : Nat) := 40*n+d

def Wide (d n : Nat) := 6≤d ∧ 489800*n≤6*d

def delay (n : Nat) := 4+8*(10205*n+1)

theorem wide (n : Nat) : Wide (delay n) n := by unfold Wide delay;omega

theorem Wide.shorter {n m d : Nat} (a : Wide d n) (h : m≤n) : Wide d m := by
  unfold Wide at *
  omega

def tape (qs : Letters) (d : Nat) := load qs (Line.clock d stripe)

theorem preserve_clock {y z : Row} {n : Nat} (e : Pins y n z) (k : Nat) :
    Pins (Line.clock k y) (19*k+n) (Line.clock k z) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.zero_add];exact e
  | succ k ih =>
    rw [Line.clock,Line.clock,show 19*(k+1)+n=19+(19*k+n) by omega]
    exact preserve safe ih

theorem preserve_control {y z : Row} {n : Nat} (e : Pins y n z) (q : Instruction) :
    Pins (control q y) (760+n) (control q z) := by
  rw [show 760+n=19+(19*39+n) by omega]
  exact preserve (op_safe q) (preserve_clock e 39)

private theorem on_left (qs : Letters) (d : Nat) :
    Pins (tape qs d) (760*qs.length+19*d) (load qs ground) := by
  induction qs with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add];exact command_word _ _
  | cons q qs ih =>
    rw [List.length_cons,show 760*(qs.length+1)+19*d=760+(760*qs.length+19*d) by omega]
    exact preserve_control ih q

private theorem on_right (qs : Letters) : Tail (load qs ground) (40*qs.length) := by
  induction qs with
  | nil => exact fun _ _ => rfl
  | cons q qs ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact control_tail ih q

/-- During all mixed commands the negative detector sites are
identical to a run on the recurrent clock background. -/
theorem quiet {r : Row} {qs : Letters} {d t : Nat} (a : LeftEq r (tape qs d))
    (u : Wide d qs.length) (e : t≤520*qs.length) :
    ¬Seen (run r t) (-6*↑(width qs.length d)) := by
  intro f
  apply Wall.quiet (fixed_clock (width qs.length d)) (show t<13*width qs.length d by
    unfold Wide width at *;omega)
  intro i l h
  rw [← f i l h]
  apply light_cone
  intro j lo hi
  unfold Wide width at *
  rw [a _ (by omega),on_left qs d _ (by omega) (by omega),on_right qs _ (by omega)]


/- Check the full negative strip of the detector up to the last
mixed command. The high endpoint is strictly negative whenever
280·n ≤ 6·d, hence every right continuation gives these same bits. -/
open Packet Plan.Packed

def scan (z : Nat) : Nat → Bool
  | 0 => !(agree 64 z 0xaaaaaaaaaaaaaaaa)
  | t+1 => !(agree 64 (z >>> (t+1)) 0xaaaaaaaaaaaaaaaa) && scan (update 1 z) t

private theorem scan_at {z n : Nat} (a : scan z n=true) (t : Nat) (l : t≤n) :
    agree 64 (evolve z t >>> (n-t)) 0xaaaaaaaaaaaaaaaa=false := by
  induction n generalizing z t with
  | zero =>
    rw [show t=0 by omega,evolve]
    simpa [scan] using a
  | succ n ih =>
    rw [scan,Bool.and_eq_true,Bool.not_eq_true'] at a
    cases t with
    | zero => exact a.1
    | succ t => rw [evolve,Nat.succ_sub_succ];exact ih a.2 _ (by omega)

def first (qs : Letters) (d : Nat) : Int :=
  -6*↑(width qs.length d)-64-520*qs.length

def window (qs : Letters) (d : Nat) :=
  pack (fun i => tape qs d (first qs d+i)) (64+1040*qs.length)

def check (d : Nat) : Letters → Bool
  | [] => true
  | q::qs => scan (window (q::qs) d) (520*(q::qs).length) && check d qs

structure Clear (qs : Letters) (d : Nat) : Prop where
  long : 6≤d
  room : 280*qs.length≤6*d
  valid : Wide d qs.length ∨ check d qs=true

theorem Clear.tail {q : Instruction} {qs : Letters} {d : Nat}
    (a : Clear (q::qs) d) : Clear qs d := by
  have l := a.room
  rw [List.length_cons] at l
  refine ⟨a.long,by omega,?_⟩
  rcases a.valid with h|h
  · exact Or.inl (h.shorter (by simp))
  rw [check,Bool.and_eq_true] at h
  exact Or.inr h.2

def compact (n : Nat) := 12+48*n

def chooseDelay (qs : Letters) :=
  if check (compact qs.length) qs then compact qs.length else delay qs.length

theorem clears (qs : Letters) : Clear qs (chooseDelay qs) := by
  unfold chooseDelay
  split
  · exact ⟨by unfold compact;omega,by unfold compact;omega,Or.inr (by assumption)⟩
  exact ⟨(wide _).1,by unfold delay;omega,Or.inl (wide _)⟩

theorem residue (qs : Letters) : chooseDelay qs%8=4 := by
  unfold chooseDelay compact delay
  split <;> omega

private theorem checked {r : Row} {qs : Letters} {d t : Nat} (a : LeftEq r (tape qs d))
    (u : Clear qs d) (e : t≤520*qs.length) :
    ¬Seen (run r t) (-6*↑(width qs.length d)) := by
  rcases u.valid with h|h
  · exact quiet a h e
  have l := u.room
  by_cases empty : qs=[]
  · subst qs
    exact quiet a ⟨u.long,by simp⟩ e
  have p : scan (window qs d) (520*qs.length)=true := by
    cases qs with
    | nil => contradiction
    | cons q qs => rw [check,Bool.and_eq_true] at h;exact h.1
  have f : Has r (first qs d) (64+1040*qs.length) (window qs d) := by
    intro i hi
    rw [a _ (by unfold first width;omega),window,pack_bit,decide_eq_true hi,Bool.true_and]
  have g := f.after (m:=64+(520*qs.length-t)) t (by omega)
  intro s
  have z := scan_at p t e
  have y : agree 64 (evolve (window qs d) t >>> (520*qs.length-t)) 0xaaaaaaaaaaaaaaaa=true := by
    apply Wall.agrees
    intro i hi
    have v : ∀ k : Fin 64, Nat.testBit 0xaaaaaaaaaaaaaaaa k.val=stripe k.val := by decide +kernel
    rw [Nat.testBit_shiftRight,g _ (by omega),s _ (by unfold first;omega) (by unfold first;omega),
      v ⟨i,hi⟩]
    change stripe _=stripe i
    unfold stripe first
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  simp [z] at y

theorem silent {r : Row} {qs : Letters} {d t : Nat} (a : LeftEq r (tape qs d))
    (u : Clear qs d) (e : t≤520*qs.length) :
    ¬detector.fires (run (place r (width qs.length d)) t) := by
  intro f
  apply checked a u e
  intro i lo hi
  let m : Int := 6*↑(width qs.length d)
  have g := seen f (i+m) (by unfold m;omega) (by unfold m;omega)
  unfold place at g
  rw [translate,show i+m-6*↑(width qs.length d)=i by unfold m;omega] at g
  rw [g]
  unfold stripe m
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

theorem changed_silent {r : Row} {qs : Letters} {d t : Nat} (a : LeftEq r (tape qs d))
    (u : Clear qs d) (e : t+98≤520*qs.length) (v : Bool) :
    ¬detector.fires (run (place (branch r v) (width qs.length d)) t) := by
  intro f
  apply checked a u (show 98+t≤520*qs.length by omega)
  intro i lo hi
  let m : Int := 6*↑(width qs.length d)
  have g := seen f (i+m) (by unfold m;omega) (by unfold m;omega)
  unfold place at g
  rw [translate,show i+m-6*↑(width qs.length d)=i by unfold m;omega] at g
  have j : run (branch r v) t i=run (run r 98) t i := by
    apply light_cone
    intro s _ z
    cases v
    · rfl
    have l := u.room
    unfold width at *
    exact if_neg (show s≠25 by omega)
  rw [run_add,← j,g]
  unfold stripe m
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

/-- The inverse tail bound of the wall holds for a mixed tape too:
all line instructions move six cells in thirteen ticks. -/
private theorem stable {r : Row} {d : Int} (h : ∀ j<d, ¬Plan.ShortAlarm.EqualPair r j)
    (i : Int) (t : Nat) (l : i+t<d) : run r t i=r i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    have g := h (i-1) (by omega)
    have p := h i (by omega)
    rw [Plan.ShortAlarm.EqualPair,Int.sub_add_cancel] at g
    rw [Plan.ShortAlarm.EqualPair] at p
    cases a : r (i-1) <;> cases b : r i <;> cases c : r (i+1) <;>
      simp [a,b,c,localRule] at g p ⊢

def Fixed (r : Row) (k : Nat) := ∀ i : Int, i< -72*k → r i=stripe i

private theorem pull {k : Nat} {r y : Row} (a : LeftEq (frame r 1) y)
    (h : Fixed y k) : Fixed r (k+1) := by
  intro i l
  have g (j : Int) (u : j< -72*k-6) : run r 13 j=stripe j := by
    have e := a (j+6) (by omega)
    change run r 13 (j+6-6)=_ at e
    rw [show j+6-6=j by omega,h _ (by omega)] at e
    rw [e]
    unfold stripe
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  have f : ∀ j : Int, j< -72*k-59 → ¬Plan.ShortAlarm.EqualPair r j := by
    intro j u p
    obtain ⟨s,lo,hi,v⟩ := Plan.ShortAlarm.advance p 13
    rw [Plan.ShortAlarm.EqualPair,g _ (by omega),g _ (by omega)] at v
    exact adjacent s v
  exact (stable f i 13 (by omega)).symm.trans (g _ (by omega))

private theorem pull_clock {k : Nat} {y : Row} (h : Fixed y k) (n : Nat) :
    Fixed (Line.clock n y) (k+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply pull _ ih
    exact clock_read (k:=1) (fun _ _ => rfl)

theorem finite (qs : Letters) (d : Nat) : Fixed (tape qs d) (width qs.length d) := by
  induction qs with
  | nil =>
    rw [List.length_nil,width,Nat.mul_zero,Nat.zero_add]
    exact Parity.clock_tail_stripe _
  | cons q qs ih =>
    rw [List.length_cons,show width (qs.length+1) d=width qs.length d+39+1 by unfold width;omega]
    apply pull _ (pull_clock ih 39)
    intro i l
    have e := (Routing.Op.ready (op_safe q) (Line.clock 39 (tape qs d))).2 i l
    change run _ 13 (i+13-19)=_ at e
    rw [show i+13-19=i-6 by omega] at e
    exact e

end Rule30.Two.Feedback.Pad
