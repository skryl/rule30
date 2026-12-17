import Rule30.BobbinLogicPendulumTap

/-! Exact first low observation at a single fixed place from the
rear. The samples are taken at whole-sweep boundaries, which need
not occur at common command times on different inputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def High (n t : Nat) := ∀i,i≤t → sample n i=some true

def Low (n t : Nat) := High n (t+1) ∧ sample n (t+2)=some false

variable {n t u k : Nat} {d : Digit}

theorem signal (n t : Nat) (h : Sync n t) :
    sample n (t+2)=some (delta 2 (Action.rep block (n+1)) t==0) := by
  obtain ⟨r,e⟩ := suffix n t h
  have p := write n t h
  rw [turns,turn,e,send.append] at p
  simp only [pre] at p
  let q := (send (turns (state n) t).write r).write
  change (send q tag).write=3+delta 2 (Action.rep block (n+1)) t at p
  rw [sample,next,turns,turn,e,send.append]
  simp only [pre]
  have f (a b : Tape) : children (a++b)=children a++children b :=
    List.flatMap_append
  rw [f,tap.append _ _ (tap.table q).1,(tap.table q).2,p]
  exact (show ∀j : Digit,some (3+j==3)=some (j==0) by decide) _

theorem high (n t : Nat) : High n (t+1) ↔ Sync n t := by
  constructor
  · intro g
    apply (sync _ _).mpr
    rcases Pendulum.first 2 (Action.rep block (n+1)) t with a|⟨i,d,l,h⟩
    · exact a
    have r := g (i+2) (by omega)
    rw [signal _ _ ((sync _ _).mpr h.1),h.2.1] at r
    exact (h.2.2 ((show ∀j : Digit,some (j==0)=some true → j=0 by decide) d r)).elim
  intro h i l
  cases i with
  | zero => exact first _
  | succ i =>
    apply following
    exact fun _ a => h _ (by omega)

theorem low (n t : Nat) : Low n t ↔ ∃d,Alarm n t d := by
  constructor
  · rintro ⟨g,r⟩
    have a := (high _ _).mp g
    rw [signal _ _ a] at r
    exact ⟨_,(alarm _ _ _).mpr ⟨(sync _ _).mp a,rfl,
      (show ∀i : Digit,some (i==0)=some false → i≠0 by decide) _ r⟩⟩
  rintro ⟨d,h⟩
  have x := (alarm _ _ _).mp h
  refine ⟨(high _ _).mpr h.1,?_⟩
  rw [signal _ _ h.1,x.2.1]
  exact (show ∀i : Digit,i≠0 → some (i==0)=some false by decide) _ x.2.2

theorem exact (n t : Nat) : High n (t+1) ↔ modulus t∣n+1 :=
  (high _ _).trans (periodic _ _)

theorem test (n t : Nat) :
    Low n t ↔ modulus t∣n+1 ∧ ¬modulus (t+1)∣n+1 := by
  constructor
  · intro h
    refine ⟨(exact _ _).mp h.1,?_⟩
    intro g
    have p := (exact n _).mpr g (t+2) (Nat.le_refl _)
    rw [h.2] at p
    contradiction
  rintro ⟨a,b⟩
  have g := (periodic t _).mpr a
  have d := (sync _ _).mp g
  apply (low _ _).mpr
  refine ⟨_,(alarm _ _ _).mpr ⟨d,rfl,?_⟩⟩
  exact fun e => b ((periodic _ _).mp ((sync _ _).mpr (d.next e)))

theorem firstLow (a : Event k t) (m : Nat) (e : n+1=5^k*m) (b : ¬5∣m) :
    Low n t :=
  (low _ _).mpr ⟨_,a.unit m e b⟩

theorem unique (a : Low n t) (b : Low n u) : t=u := by
  obtain ⟨_,h⟩ := (low _ _).mp a
  obtain ⟨_,g⟩ := (low _ _).mp b
  exact (((alarm _ _ _).mp h).unique ((alarm _ _ _).mp g)).1

theorem permanent (n : Nat) : (∀t,sample n t=some true) ↔ Forever n := by
  constructor
  · intro g t
    exact (high _ _).mp (fun i _ => g i)
  intro g t
  exact (high _ _).mpr (g t) t (Nat.le_succ _)

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
