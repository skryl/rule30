import Rule30.BobbinLogicReturnCyclerTwinWriter

/-! The first variable population determines exactly how far two
normalized front controllers may disagree. A longer prefix must
follow the population, cell for cell, up to the shorter cut. The
cursor there is also forced. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
set_option Elab.async false

def onward (active : Bool) (p : Digit) := if active then p+2 else p

inductive Gap (active : Bool) : Digit → Tape → Digit → Prop where
  | nil (p : Digit) : Gap active p [] p
  | cons {p q : Digit} {w : Tape} (h : Gap active (onward active p) w q) :
      Gap active p ((p+1)::w) q

def Leads (active : Bool) (p : Digit) (a : Tape) (q : Digit) (b : Tape) :=
  ∃ w, b=a++w ∧ Gap active p w q

def Aligned (active : Bool) (p : Digit) (a : Tape) (q : Digit) (b : Tape) :=
  Leads active p a q b ∨ Leads active q b p a

def population (active : Bool) (n : Nat) := if active then Five.store n else Reel.ticks 2 n

def emit (active : Bool) (p : Digit) (n : Nat) (w : Tape) :=
  (send p (population active n++w)).ones

theorem advance (active : Bool) (p : Digit) (n : Nat) (w : Tape) :
    emit active p (n+1) w=(p+1)::emit active (onward active p) n w := by
  have h : ∀i : Digit, (send i Five.unit).ones=[i+1] ∧ (send i Five.unit).write=i+2 :=
    by decide
  cases active
  · simp only [emit,population,Bool.false_eq_true,if_false,Reel.ticks,rep,
      List.append_assoc,send.append,pre,onward,send.cons,send.nil,next,put]
    rfl
  · simp only [emit,population,if_true,Five.store,rep,List.append_assoc,send.append,
      (h p).1,(h p).2,pre,onward]
    rfl

variable {active : Bool} {p q : Digit} {m n : Nat} {w a b u v : Tape}

theorem track (h : emit active p m u=w++emit active q (n+1) v) (l : w.length<m) :
    Gap active p w q := by
  induction w generalizing m p with
  | nil =>
    cases m with
    | zero => omega
    | succ m =>
      rw [advance,List.nil_append,advance] at h
      have j : p=q := (show ∀ x y : Digit, x+1=y+1 → x=y by decide) _ _
          (List.cons.inj h).1
      subst q
      exact .nil _
  | cons i w ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [advance,List.cons_append] at h
      rw [List.length_cons] at l
      obtain ⟨e,d⟩ := List.cons.inj h
      subst i
      exact .cons (ih d (by omega))

theorem align (h : a++emit active p n u=b++emit active q n v)
    (l : a.length+b.length<n) : Aligned active p a q b := by
  cases n with
  | zero => omega
  | succ n =>
    rcases List.append_eq_append_iff.mp h with ⟨w,j,t⟩|⟨w,j,t⟩
    · left
      rw [j,List.length_append] at l
      exact ⟨_,j,track t (by omega)⟩
    · right
      rw [j,List.length_append] at l
      exact ⟨_,j,track t (by omega)⟩

theorem passive {w : Tape} (h : Gap false p w q) :
    p=q ∧ w=Reel.ticks (p+1) w.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons p q w g ih =>
    refine ⟨ih.1,?_⟩
    exact congrArg (List.cons (p+1)) ih.2

theorem quiet (h : Aligned false p a q b) : p=q ∧
    ∃ j k : Nat, a++Reel.ticks (p+1) j=b++Reel.ticks (p+1) k := by
  rcases h with ⟨w,e,g⟩|⟨w,e,g⟩
  · obtain ⟨t,j⟩ := passive g
    exact ⟨t,_,0,by rw [e,←j]; exact (List.append_nil _).symm⟩
  · obtain ⟨t,j⟩ := passive g
    exact ⟨t.symm,0,_,by rw [e,←t,←j]; exact List.append_nil _⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
