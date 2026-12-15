import Rule30.CompassBellCrestLoomWire

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)
open HiddenTile
open Difference (detector firstAt)

def Valid (w : Word) := ∃ h xs,w=seed h xs
def compile (w : Word) := jobs (script w)
def code := HistoryTag.attach (Restart.code compile)
def board (w : Word) := code.row w

variable {w : Word} {k j : Nat} {b c : Bool}

theorem limit (w : Word) : HistoryTag.cap (Restart.code compile) w=3760 := by
  simp only [HistoryTag.cap,Restart.code,Restart.install,List.length_ofFn,compile,radius]
  unfold Restart.base;omega

theorem installed (w : Word) : Holds (script w) (board w) := by
  have p : Restart.State (compile w) ((Restart.code compile).row w) := Restart.initial _ _
  intro i hi
  rw [radius] at hi
  rw [board,code,HistoryTag.below _ _ (by rw [limit];omega)]
  exact p i (by rw [compile,radius];exact hi)

theorem patch (w : Word) :
    (code.data w).length=100344+164276*(script w).length+2*w.length := by
  rw [code,HistoryTag.extent,HistoryTag.tip,limit]
  simp only [Restart.code,Restart.install,Restart.base,compile,duration]
  omega

theorem valid (h : Nat) (xs : Data) : Valid (seed h xs) := ⟨h,xs,rfl⟩

theorem Valid.result (e : Valid w) : Result w (script w) := by
  obtain ⟨h,xs,rfl⟩ := e
  exact scriptResult h xs

theorem Valid.outcome (e : Valid w) :
    (Grows w ∧ ¬detector.eventually (board w)) ∨
      ∃k b,First w (8*k+5) ∧ firstAt (board w) (whenAt k b) := by
  rcases e.result with ⟨q,l⟩|⟨i,a,f,g⟩
  · exact .inl ⟨l,quiet (installed _) q⟩
  exact .inr ⟨_,_,g,physical (installed _) f⟩

theorem Valid.eventually (e : Valid w) :
    detector.eventually (board w) ↔ Halts CTS.next target.marked (initial w) := by
  rcases e.outcome with ⟨g,q⟩|⟨k,b,f,p⟩
  · refine ⟨fun l => False.elim (q l),?_⟩
    rintro ⟨j,a⟩
    exact False.elim (g.silent j a)
  exact ⟨fun _ => ⟨_,f.2⟩,fun _ => ⟨_,p.1⟩⟩

theorem whenUnique (q : whenAt j c=whenAt k b) : j=k ∧ c=b := by
  unfold whenAt delay at q
  cases c <;> cases b <;> simp at q ⊢ <;> omega

theorem Valid.first (e : Valid w) (a : firstAt (board w) (whenAt k b)) :
    First w (8*k+5) := by
  rcases e.outcome with ⟨_,q⟩|⟨i,c,f,p⟩
  · exact False.elim (q ⟨_,a.1⟩)
  obtain ⟨rfl,rfl⟩ := whenUnique (Nat.le_antisymm (p.2 _ a.1) (a.2 _ p.1))
  exact f

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
