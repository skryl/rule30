import Rule30.PentaSpliceChimeRepeat

/-! For the trial family, a single literal fourteen-cell word
on the moving cursor suffices for the entire alarm. -/
namespace Rule30.Penta.Splice.Chime
open Packet Routing Routing.Op
open Rule30.Two.Feedback.Control
open Center.Reverse (word)
set_option Elab.async false
variable {j : Int} {n a i t : Nat} {x : Row} {z : Tape} {d : Bool}

def contact (m : Nat → Row) (t : Nat) :=
  word (m t) (pointer m t-4) 14=12679

private theorem exactWord (h : Has x j n a) (l : a<2^n) : word x j n=a := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases e : k<n
  · rw [Center.word_bit _ _ e,h k e]
  have g := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt e)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l g)]

private theorem matchWord (e : word x (j-4) 14=12679) :
    word x j 5=24 ∧ x (j-4)=true ∧ x (j+9)=true := by
  have p (k : Nat) (h : k<14) : (12679:Nat).testBit k=x (j-4+k) := by
    rw [←e,Center.word_bit _ _ h]
  refine ⟨exactWord ?_ (by decide),?_,?_⟩
  · intro k l
    have q : (24:Nat).testBit k=(12679:Nat).testBit (4+k) :=
      (show ∀k : Fin 5,(24:Nat).testBit k.val=(12679:Nat).testBit (4+k.val)
        by decide +kernel) ⟨k,l⟩
    rw [q,p _ (by omega),show j-4+↑(4+k:Nat)=j+↑k by omega]
  · rw [show x (j-4)=x (j-4+↑(0:Nat)) by simp,←p 0 (by decide)];rfl
  rw [show j+9=j-4+↑(13:Nat) by omega,←p _ (by decide)];rfl

private theorem present (h : z.live x i d)
    (m : (z.code i).1=true) (q : ((z.code i).2 || d)=true) :
    word (run x 13) (-17) 14=12679 := by
  have b := fed h.read ((z.code i).2 || d)
  rw [actual h.read] at b
  have r := readied (Dense.shielded (safe (z.code i).1 ((z.code i).2 || d))) b.1
  have v : Has (entry x) (-19) 19 (key (z.code i).1 ((z.code i).2 || d)) := r.1
  rw [m,q] at v
  apply exactWord _ (by decide)
  intro k l
  have w : (12679:Nat).testBit k=(key true true).testBit (5+k) :=
    (show ∀k : Fin 14,(12679:Nat).testBit k.val=(key true true).testBit (5+k.val)
      by decide +kernel) ⟨k,l⟩
  rw [w,v _ (by omega),entry,Recurrent.frame]
  congr 1;omega

theorem literal (z : Tape) (d : Bool) (t : Nat) :
    contact (run (z.begin d)) t ↔ alarm Trials.test (run (z.begin d)) t=true := by
  constructor
  · intro e
    obtain ⟨a,b,c⟩ := matchWord e
    rw [alarm,read]
    simp only [a,b,c,flag,Trials.test];rfl
  intro h
  have q := normal z d
  obtain ⟨i,rfl,u⟩ := (q.sounds _ _).mp h
  simp only [Trials.test,pair,Bool.and_eq_true] at u
  have g := present (z.runAt d i) u.1 u.2
  have w : run (walk (z.begin d) i) 13=fun l => run (z.begin d) (65*i+13) (l-27*↑i) :=
    funext (position _ _ _)
  rw [w,translated] at g
  rw [contact,q.track i (by decide),show seat 13= -13 by decide,show
      (-13:Int)-27*↑i-4= -17-27*↑i by omega]
  exact g

theorem exhausted (u : Source) (h : u.test=Trials.test) (d : Bool) :
    let x := (u.tape.compile 0 u.r (fun w => w.headD false)).row [d]
    Halts CTS.next CTS.halted (u.start d) ↔ ∃t,contact (run x) t := by
  rw [u.loop.built,u.empties,h]
  exact exists_congr fun t => (literal u.tape d t).symm

theorem repeated (n t : Nat) :
    contact (run ((Trials.tape n).begin false)) t ↔ ∃k,n≤k ∧ t=65*(3*k+2)+13 :=
  (literal _ _ _).trans (Trials.repeatSignal n t)

end Rule30.Penta.Splice.Chime
