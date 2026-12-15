import Rule30.QuickStopFreeSpanCut
import Rule30.QuickStopChordResult

/-! All 1007 consecutive trial indices on one receiver. Only the eastern input varies. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

def master := Chord.flip true 66 (seedRow (Chord.plain true))
def word (j : Nat) := extract master 1006 j (radius j)
def uniform (j : Nat) := extract master 1006 j (radius 1006)

theorem last : Fast master 1006 := by
  have p : 66<Chord.total true := by decide
  have q := Chord.baseline true
  have l : Chord.waits true 66=1006 := by decide +kernel
  rw [←l]
  exact speedy (Chord.prepared p q).1 (Chord.issuedAt p q).1 (by omega)

theorem program (j : Nat) (g : j≤1006) :
    (word j).length=11*j+5 ∧ Fast (code.row (word j)) j :=
  ⟨length _ _,last.compile g (Nat.le_refl _)⟩

theorem board (j : Nat) (g : j≤1006) :
    (uniform j).length=11071 ∧ Fast (code.row (uniform j)) j :=
  ⟨length _ _,last.compile g (by unfold radius;omega)⟩

theorem choiceAt (j : Nat) (g : j≤1006) :
    First (Lead.signal (code.row (word j))) (11*j+5) ∧
    Map.Loss (code.row (word j)) (11*j+32) :=
  ⟨(program j g).2.warning,(program j g).2.loss⟩

theorem disjoint (p : i<j) (g : j≤1006) :
    uniform i≠uniform j := by
  intro eq
  have a := (board i (by omega)).2.loss.2.1 (due i)
  rw [eq,(board j g).2.loss.2.1] at a
  have e := a.mpr rfl
  unfold due at e;omega

theorem exact (t : Nat) :
    (∃x,Primed x ∧ reports x t) ↔ ∃j,t=due j ∧ ∃x,Fast x j := by
  constructor
  · rintro ⟨x,a,g⟩
    obtain ⟨k,h,rfl⟩ := (a.exact.2.2.2 _).mp g
    rcases Lead.timing a h with u|u
    · exact ⟨k,by unfold due;omega,x,a,h,u.1⟩
    exact ⟨1,u.2.2.2,_,last.advance (by decide)⟩
  rintro ⟨j,rfl,x,h⟩
  exact ⟨_,h.1,(h.loss.2.1 _).mpr rfl⟩

theorem noMissingDates (g : ∃x,Primed x ∧ reports x (due k)) (l : j≤k) :
    ∃w : List Bool,w.length=radius j ∧ Map.Loss (code.row w) (due j) := by
  obtain ⟨i,e,x,p⟩ := (exact _).mp g
  have u : i=k := by unfold due at e;omega
  subst i
  exact ⟨_,length _ _,(p.compile l (Nat.le_refl _)).loss⟩

end Rule30.Quick.Stop.Free.Port.Span
