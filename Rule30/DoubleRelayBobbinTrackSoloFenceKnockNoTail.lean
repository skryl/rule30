import Rule30.DoubleRelayBobbinTrackSoloFenceKnockOther

/-! A periodic western exterior is impossible even for another realization giving this same station column after some cutoff. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Lock

variable {x y : Row} {s : Job}

def NoTail (x : Row) := ∀m p : Nat,0<p → ∃d≥m,x (11-↑d)≠x (11-↑(d+p:Nat))

theorem allFour (s : Job) :
    NoTail s.row ∧ NoTail (Pair.row s) ∧ NoTail (Call.row s) ∧ NoTail (row s) := by
  refine ⟨?_,?_,?_,west s⟩
  · intro m p z
    obtain ⟨d,h,_,e⟩ := fence s (m+p) (m:=m) (by have := s.later (m+p);omega) z
    exact ⟨d,h,e⟩
  · intro m p z
    obtain ⟨d,h,_,e⟩ := dual s (m+p) (m:=m) (by have := Pair.later s (m+p);omega) z
    exact ⟨d,h,e⟩
  intro m p z
  obtain ⟨d,h,_,e⟩ := call s (m+p) (m:=m) (by have := Call.later s (m+p);omega) z
  exact ⟨d,h,e⟩

theorem sameColumn (s : Job) (cut : Nat)
    (a : ∀t≥cut,run y t 11=run (row s) t 11) : NoTail y := by
  intro m p z
  let n := cut+m+p
  let w := stage s n
  have b : s.start+(cut+m+p)≤w.beginAt := later s n
  have e : w.beginAt+20≤visit s n := (reach s n).1
  have f : Starts w y := fun t l r => (a t (by omega)).trans ((window s n).pilot t l r)
  have g := (window s n).last (t:=visit s n-5) (by change _=visit s n;omega)
  have u := f.pair (m:=m) (by omega) z (visit s n-5+3) (by omega)
    ((a _ (by omega)).trans g.2.2.1) ((a _ (by omega)).trans g.2.2.2)
  obtain ⟨d,h,_,q⟩ := broken u
  exact ⟨d,h,q⟩

end Lock

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
