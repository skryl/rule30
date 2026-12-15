import Rule30.DoubleTapePentReportCode
import Rule30.DoubleTapePentWord

/-!
Run an arbitrary finite word with one external pin. The pin can be
set anew every 6201 ticks. Every other site is unchanged at each
intervention. The same terminal detector works for all choices,
including the original orbit when the programmed bits are retained.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Word
open Two.Feedback Report
set_option Elab.async false

def write (x : Row) (b : Bool) : Row :=
  fun j => if j= -249 then b else run x 533 j

def drive : List Bool → Row → Nat → Row
  | [],x,t => run x t
  | b::w,x,t =>
    if t<533 then run x t
    else if t<6201 then run (write x b) (t-533)
    else drive w (run (write x b) 5668) (t-6201)

theorem sampled (w : List Bool) {i : Nat} (l : i<w.length) (x : Row) :
    drive w x (6201*i+533) (-249)=w[i] := by
  induction w generalizing x i with
  | nil => simp at l
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [drive,if_neg (by omega),if_neg (by omega),
        show 6201*(i+1)+533-6201=6201*i+533 by omega]
      exact ih (by simpa using l) _

variable {x y : Row} {q : State} {p : Stream} {a : Bool} {i n t : Nat}

theorem written (l : Down x ((literal a).make y)) (m : Mode x q) (b : Bool) :
    let z := run (write x b) 5668
    Down z y ∧ Mode z (label (Five.act b (label q))) := by
  have e := pin (b:=a) l m
  by_cases h : b=a
  · subst b
    have eq : write x a=run x 533 := by
      funext j
      rw [write]
      split
      · subst j;exact e.symm
      rfl
    have v := (Loop.send (p:=literal a) l m).2
    rw [literal_next,literal_period] at v
    dsimp only
    rw [eq,←run_add]
    exact v
  have eq : write x b=changed x := by
    funext j
    rw [write,changed,Recurrent.toggle]
    split
    · subst j;rw [e];cases b <;> cases a <;> simp_all
    rfl
  dsimp only
  rw [eq,show b=(!a) by cases a <;> cases b <;> simp_all]
  exact switched (b:=a) l m

private theorem quiet (l : Down (run x n) (Report.lower p i t)) {k : Nat}
    (f : k≤n) (g : n≤9292) : ¬alarm.fires (run x k) := by
  intro a
  have r : ∃ v : Loop, ∃ y, Down (run x n) (v.make y) := by
    unfold Report.lower at l
    cases h : i-t with
    | zero => rw [h,Report.load] at l;exact ⟨_,_,l⟩
    | succ d => rw [h,Report.load] at l;exact ⟨_,_,l⟩
  obtain ⟨v,y,d⟩ := r
  rw [show n=k+(n-k) by omega,run_add] at d
  exact no_open a d (by omega)

theorem driven (w : List Bool) (p : Stream) (lits : ∀ i, ∃ b, p i=literal b)
    (eq : i+w.length=n) (l : Down x (Report.lower p n i)) (m : Mode x q) (t : Nat) :
    alarm.fires (drive w x t) ↔ t=6201*w.length+6566 ∧ Five.eval w (label q)=0 := by
  induction w generalizing x i q t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at eq
    subst i
    rw [drive,Report.final l m]
    have e : label q=0 ↔ q=0 := (show ∀ r : State, label r=0 ↔ r=0 by decide) q
    simp [Five.eval,e]
  | cons b w ih =>
    rw [List.length_cons] at eq
    obtain ⟨a,h⟩ := lits i
    rw [lower_next (by omega : i<n),h] at l
    have f := written (a:=a) l m b
    dsimp only at f
    rw [drive,List.length_cons,Five.eval]
    split
    · have r := (Loop.send (p:=literal a) l m).2.1
      rw [literal_period] at r
      exact iff_of_false (quiet r (by omega) (by decide)) (by omega)
    split
    · exact iff_of_false (quiet f.1 (by omega) (by decide)) (by omega)
    rw [ih (i:=i+1) (by omega) f.1 f.2,unlabel]
    exact and_congr_left' (by omega)

theorem substitute (u w : List Bool) (l : u.length=w.length) (q : State) (t : Nat) :
    alarm.fires (drive w (Report.word (program u) u.length q) t) ↔
      t=6201*w.length+6566 ∧ Five.eval w (label q)=0 :=
  driven w (program u) (fun _ => ⟨_,rfl⟩) (by omega : 0+w.length=u.length)
    (Report.down _ _ _) (Report.here _ _ _) t

theorem no_change (w : List Bool) (x : Row)
    (h : ∀ i (l : i<w.length), run x (6201*i+533) (-249)=w[i]) (t : Nat) :
    drive w x t=run x t := by
  induction w generalizing x t with
  | nil => rfl
  | cons b w ih =>
    have e : write x b=run x 533 := by
      funext j
      rw [write]
      split
      · subst j;exact (h 0 (by simp)).symm
      rfl
    rw [drive,e]
    split
    · rfl
    split
    · rw [←run_add,show 533+(t-533)=t by omega]
    rw [←run_add,show 533+5668=6201 by rfl,ih,←run_add,show 6201+(t-6201)=t by omega]
    intro i l
    rw [←run_add,show 6201+(6201*i+533)=6201*(i+1)+533 by omega]
    exact h (i+1) (by simpa using l)

theorem autonomous (w : List Bool) (q : State) (t : Nat) :
    let x := Report.word (program w) w.length q
    drive w x t=run x t := no_change w _ (fun _ l => command (Report.patch _ _ _) l) t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Word
