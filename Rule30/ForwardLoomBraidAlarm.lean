import Rule30.ForwardLoomBraidLaunch
import Rule30.ForwardLoomSeamScope

/-! The joined row can have an arbitrary infinite eastern exterior.
No assumption on that exterior is needed to prove first occurrence
or everlasting silence of the one-site, two-time alarm. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Seam Watched.Control

variable {X Z : Row} {f : Key} {a b d : Bool} {w : Word} {k : Nat}

theorem Joined.dated (h : Joined Z d w) : Dated Z (Rejoin.verdict d w) := by
  have a (m : Nat) : ∃y,LeftOf Z y (13+↑m) ∧ Dated y (Rejoin.verdict d w) := by
    obtain ⟨y,i,g⟩ := fill h (routeOK d).2.2 m
    exact ⟨_,g,comparable i⟩
  cases e : Rejoin.verdict d w with
  | some i =>
    obtain ⟨_,y,z⟩ := a (date i)
    rw [e] at z
    exact y.align z
  | none =>
    have c (j : Nat) : beat Z j=true := by
      obtain ⟨_,y,z⟩ := a (2*j+1)
      rw [e] at z
      rw [beat,y.propagate _ _ (by omega)]
      exact z.2.1 j
    refine ⟨?_,c,?_⟩
    · rintro ⟨t,s⟩
      obtain ⟨_,y,z⟩ := a t
      rw [e] at z
      exact z.1 ⟨t,(y.received (by omega)).mp s⟩
    rintro ⟨t,p⟩
    exact Bool.false_ne_true ((adjacent p).symm.trans (c _))

def Flight (X : Row) (k : Nat) (d : Bool) (w : Word) :=
  Joined (run X (2*k)) d w ∧ ∀j,j<k → beat X j=true

variable (h : Flight X k d w)
include h

theorem Flight.travel : Recall.Travel X (2*k) (run X (2*k)) := by
  refine ⟨rfl,?_⟩
  intro j l e
  exact Bool.false_ne_true ((adjacent e).symm.trans (h.2 (j/2) (by omega)))

theorem Flight.quiet (e : Rejoin.verdict d w=none) :
    ¬doubleLow X ∧ ∀j,beat X j=true := by
  have g := h.1.dated
  rw [e,Dated] at g
  refine ⟨h.travel.quiet g.2.2,?_⟩
  intro j
  by_cases l : j<k
  · exact h.2 _ l
  rw [beat,show 2*j+1=2*k+(2*(j-k)+1) by omega,run_add]
  exact g.2.1 _

theorem Flight.loud {i : Nat} (e : Rejoin.verdict d w=some i) :
    firstGap X (2*k+date i) ∧ Missing X (k+(10*i+10)) ∧
      flag (run X (2*k+date i))=[true,true] := by
  have g := h.1.dated
  rw [e,Dated] at g
  have r (j : Nat) : beat X (k+j)=beat (run X (2*k)) j := by
    rw [beat,beat,show 2*(k+j)+1=2*k+(2*j+1) by omega,run_add]
  refine ⟨h.travel.loud g.2.2,⟨(r _).trans g.2.1.1,?_⟩,?_⟩
  · intro j u
    by_cases l : j<k
    · exact h.2 j l
    rw [show j=k+(j-k) by omega,r]
    exact g.2.1.2 _ (by omega)
  rw [run_add]
  exact g.1.2

theorem Flight.exact : Halts CTS.next marked (Rejoin.source d w) ↔ doubleLow X := by
  rw [Rejoin.mark]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨_,(h.loud e).1.1⟩
  intro g
  cases e : Rejoin.verdict d w with
  | none => exact False.elim ((h.quiet e).1 g)
  | some i => exact ⟨i,rfl⟩

omit h

theorem Prepared.flight (a0 : Prepared X f a b w) : Flight X 77 (evaluate f a b) w := a0.joined

theorem Prepared.intervene (a0 : Prepared X f a b w) :
    Flight (Recall.reverseAt (run X 12) 108) 71 (!(evaluate f a b)) w := a0.start.1.change.endAt

theorem Prepared.alarm (a0 : Prepared X f a b w) :
    (Halts CTS.next marked (Rejoin.source (evaluate f a b) w) ↔ doubleLow X) ∧
    (Halts CTS.next marked (Rejoin.source (!(evaluate f a b)) w) ↔
      doubleLow (Recall.reverseAt (run X 12) 108)) := ⟨a0.flight.exact,a0.intervene.exact⟩

theorem Prepared.series {m n : Nat} (a0 : Prepared X f a b (Rejoin.series m n)) :
    (evaluate f a b=true → firstGap X (174+40*m)) ∧
    (evaluate f a b=false → ¬doubleLow X ∧ ∀j,beat X j=true) := by
  have g := Rejoin.named (evaluate f a b) m n
  constructor
  · intro e
    rw [if_pos e] at g
    rw [show 174+40*m=2*77+date (2*m) by unfold date shift;omega]
    exact (a0.flight.loud g).1
  intro e
  rw [if_neg (by simp [e])] at g
  exact a0.flight.quiet g

end Rule30.ForwardLoom.Braid.Intake
