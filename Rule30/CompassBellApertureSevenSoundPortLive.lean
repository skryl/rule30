import Rule30.CompassBellApertureSevenSoundPortLoop

/-! On every quiet trial the gate admits a one-cell diagnostic at
the same site, independently of all earlier inspections. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Canal (Lower)

variable {x y : Row} {n : Nat}

def Fired (y : Row) :=
  (∀i<8,face (run y i)=beat (4+i) ∧ ¬alarmBit.fires (run y i)) ∧
  face (run y 8)=(false,false,true,false) ∧ alarmBit.fires (run y 8)

theorem localTest (h : Lower x 0 4) (k : Front x) (p : passes x=false) : Fired x := by
  have a := trip h k p
  have f := disturbed a.1.2 ((Canal.atZero _).mpr a.2) rfl
  refine ⟨?_,f,(alarmBit_iff _).mpr f⟩
  intro i l
  by_cases u : i<7
  · exact ⟨normal (a.1.1 i u).1,Sound.silent (a.1.1 i u).1⟩
  rw [show i=7 by omega]
  exact ⟨normal a.1.2,Sound.silent a.1.2⟩

theorem openPin (h : Lower x 0 4) (k : Front x) (p : passes x=true) :
    x 4=true ∧
    (∀b,(alarmBit.fires (run (trial x 4 b) 8) ↔ b=false)) ∧
    Fired (flipCell x 4) := by
  have u : x 4=true := (Bool.and_eq_true_iff.mp p).1
  have a : Lower (trial x 4 false) 0 4 := by
    intro i;rw [trial,if_neg (by omega),h]
  have e : Front (trial x 4 false) := by simpa [Front,trial] using k
  have g := localTest a e (by simp [passes,permit,trial])
  have v : trial x 4 true=x := by
    funext i
    unfold trial
    split
    · subst i;exact u.symm
    rfl
  refine ⟨u,?_,by rwa [flipCell,u]⟩
  intro b
  cases b with
  | false => exact iff_of_true g.2.2 rfl
  | true =>
    rw [v]
    exact iff_of_false (Sound.silent ((renew h k p).1.1 8 (by decide)).1) (by decide)

theorem live (h : Armed x) (g : Clear x (n+1)) :
    let z := run x (test n)
    Front z ∧ z 4=true ∧
    (∀b,(alarmBit.fires (run (trial z 4 b) 8) ↔ b=false)) ∧
    Fired (flipCell z 4) := by
  have e := continued h (n:=n) (fun i l => g i (by omega))
  exact ⟨e.2.2,openPin e.2.1 e.2.2 (g n (by omega))⟩

theorem always (h : Armed x) (p : Rings x) (n : Nat) :
    let z := run x (test n)
    z 4=true ∧ Fired (flipCell z 4) :=
  have a := live h (n:=n) (fun i _ => (characterize h).2.2.mp p i)
  ⟨a.2.1,a.2.2.2⟩

theorem necessary (h : Armed x) (p : Break x (test n+8)) :
    Clear x n ∧ sample x n=false := by
  have q : Clear x n := by
    by_cases a : ∃j<n,sample x j=false
    · obtain ⟨i,l,e⟩ := a
      obtain ⟨j,g,u⟩ := earliest x ⟨i,e⟩
      have b : j≤i := Nat.le_of_not_lt (fun r => Bool.false_ne_true (e.symm.trans (g i r)))
      exact False.elim (p.first.2 _ (show test j+8<test n+8 by unfold test;omega)
        (departure h g u).2.first.1)
    intro i l
    cases e : sample x i
    · exact False.elim (a ⟨i,l,e⟩)
    rfl
  refine ⟨q,?_⟩
  cases e : sample x n with
  | false => rfl
  | true =>
    have w := continued h q
    have z := renew w.2.1 w.2.2 e
    have a := p.first.1
    rw [run_add] at a
    exact False.elim (Sound.silent (z.1.1 8 (by decide)).1 a)

end Rule30.Watched.Control.Seven.Edge.Sound.Port
