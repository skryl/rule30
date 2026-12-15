import Rule30.CompassBellApertureSevenRippleSocket

namespace Rule30.Watched.Control.Seven.Edge.Ripple
open Twist (Command cost remaining lower combined endSite)

variable {s : Row} {r : Nat} {cs : List Command} {b : Bool} {g : Command}

theorem passList (xs ys : List Command) (h : State s r (xs++ys) b g) :
    ∃ y,Gap s (cost xs) y ∧ State y r ys (Twist.final xs b) g := by
  induction xs generalizing b s with
  | nil => exact ⟨_,Gap.refl _,h⟩
  | cons a xs ih =>
    rw [List.cons_append] at h
    obtain ⟨x,j,f⟩ := h.dispatch
    obtain ⟨z,k,u⟩ := ih f
    rw [Twist.span]
    exact ⟨z,j.trans k,u⟩

theorem State.answer (h : State s r cs b g) :
    Result s (Twist.next g (Twist.final cs b)) (due r cs+6) := by
  obtain ⟨y,a,u⟩ := passList cs [] (by rw [List.append_nil];exact h)
  have v := u.stop
  rw [due,Nat.add_assoc,Result]
  rw [Result] at v
  split
  · rename_i f;rw [if_pos f] at v;exact a.completes v
  rename_i f;rw [if_neg f] at v
  exact fun x => v (a.eventual.mp x)

theorem State.records (h : State s r cs b g) : Twist.Trace r cs b s := by
  obtain ⟨u,x,v,rfl⟩ := h
  obtain ⟨k,q,_⟩ := Twist.transmit v u
  have e := stable v u
  apply Twist.copy k
  intro d w i l
  have a : d≤due r cs := by unfold due;omega
  let y := delayRail (Twist.reader g) (0+d) (due r cs-d)
  have p := prelude y (d:=0) (n:=d) e (fun j t => q j (by omega))
  have z : delayRail (Twist.reader g) 0 (due r cs)=delayRail y 0 d := by
    unfold y
    rw [←Duet.Loop.delay_add,Nat.add_sub_of_le a]
  rw [z,p.eq,paste,if_neg (by omega)]

theorem State.face (h : State s r cs b g) : s (endSite (remaining r cs)+3)=b := by
  obtain ⟨_,x,v,rfl⟩ := h
  have a := (Twist.finite r cs).upper (endSite (remaining r cs)+3) (by omega)
  rw [paste,if_neg (by unfold endSite;omega),combined,Torch.base a,v.face]

def word (xs ys : List Command) := xs++keep::ys
def time (xs : List Command) := 56+cost xs+28
def base (xs ys : List Command) := Twist.rest (word xs ys).length
def point (xs ys : List Command) := site (remaining (base xs ys) ys)
def sample (xs ys : List Command) (g : Command) :=
  run (Twist.initial (word xs ys) g) (time xs)
def changed (xs ys : List Command) (g : Command) := flip (sample xs ys g) (point xs ys)

theorem single (xs ys : List Command) (g : Command) :
    let r := base xs ys
    let b := Twist.final xs false
    let a := Twist.initial (word xs ys) g
    let z := changed xs ys g
    (∀ i<time xs,¬alarm.fires (run a i)) ∧ sample xs ys g (point xs ys)=b ∧
    State (run (sample xs ys g) 252) r ys b g ∧
    State (run z 252) r ys (!b) g ∧
    Result z (Twist.next g (Twist.final ys (!b))) (252+(due r ys+6)) := by
  obtain ⟨s,a,h⟩ := origin (word xs ys) g
  obtain ⟨y,f,k⟩ := passList xs (keep::ys) h
  obtain ⟨u,v,d,p,q⟩ := k.toggle
  obtain ⟨t,w,e⟩ := k.dispatch
  have m : Twist.next keep (Twist.final xs false)=Twist.final xs false := by
    cases Twist.final xs false <;> rfl
  rw [m] at e
  have l : Gap (Twist.initial (word xs ys) g) (time xs) (run y 28) :=
    (a.trans f).trans ⟨rfl,u⟩
  have j : sample xs ys g=run y 28 := l.eq
  dsimp only [changed,point,base]
  rw [j,←run_add,show 28+252=280 by decide,w.eq,p.eq]
  refine ⟨l.silent,v,e,q,?_⟩
  have z := q.answer
  rw [Result] at z ⊢
  split
  · rename_i r;rw [if_pos r] at z;exact p.completes z
  rename_i r;rw [if_neg r] at z
  exact fun v => z (p.eventual.mp v)

theorem opposite (xs ys : List Command) (g : Command) :
    let b := Twist.final xs false
    let i := endSite (remaining (base xs ys) ys)+3
    run (sample xs ys g) 252 i=b ∧ run (changed xs ys g) 252 i=(!b) ∧
    Twist.Trace (base xs ys) ys b (run (sample xs ys g) 252) ∧
    Twist.Trace (base xs ys) ys (!b) (run (changed xs ys g) 252) := by
  obtain ⟨_,_,h,k,_⟩ := single xs ys g
  exact ⟨h.face,k.face,h.records,k.records⟩

end Rule30.Watched.Control.Seven.Edge.Ripple
