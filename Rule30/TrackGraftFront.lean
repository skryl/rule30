import Rule30.MarkerContact

/-! A stop signal timed by an advancing boundary. At exactly
84 ticks from its launch, this register exhibits an eleven-cell
word that cannot recur at the same coordinates, for any east
extension whatsoever. -/
namespace Rule30.TrackGraft
open RightMemory
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 15000000

def imprint (i : Nat) := if i=0 then false else col (i-1) 4

private theorem omitted : ∀ n : Fin 101,∀ r : Fin 10,
    ¬∀ i : Fin 11,col (n.val+i.val) r.val=imprint i.val := by decide +kernel

private theorem short_run : ∀ r : Fin 10,4<r.val →
    ¬∀ i : Fin 10,col i.val r.val=imprint (i.val+1) := by decide +kernel

variable {x : Row}

theorem launches (h : Ready x (-130) false) (i : Nat) :
    run x 84 (-121-↑i)=imprint i := by
  have q := h.travel 8
  cases i with
  | zero =>
    exact q.read (t:=4) (by decide)
  | succ i =>
    rw [show (-121:Int)-↑(i+1:Nat)=-130+↑(8:Nat)-↑i by omega]
    exact Marker.columns q 4 (by decide) i

theorem retired (h : Ready x (-130) false) (s : Nat) (l : 84<s) :
    ¬∀ i : Fin 11,run x s (-121-↑i.val)=imprint i.val := by
  intro m
  have e (n : Nat) : run x s (-130+↑(s/10:Nat)-↑n)=col n (s%10) := by
    have p := Marker.columns (h.travel (s/10)) (s%10) (by omega) n
    rwa [←run_add,show 10*(s/10)+s%10=s by omega] at p
  by_cases g : s<90
  · apply short_run ⟨s%10,by omega⟩ (by dsimp;omega)
    intro i
    have a := m ⟨i.val+1,by omega⟩
    dsimp only at a ⊢
    rw [←e,show (-130:Int)+↑(s/10:Nat)-↑i.val=-121-↑(i.val+1:Nat) by omega,a]
  apply omitted ⟨(s/10-9)%101,by omega⟩ ⟨s%10,by omega⟩
  intro i
  dsimp only
  rw [Marker.mod_col,show ((s/10-9)%101+i.val)%101=(s/10-9+i.val)%101 by omega,
    ←Marker.mod_col,←e,show (-130:Int)+↑(s/10:Nat)-↑(s/10-9+i.val:Nat)=-121-↑i.val by omega,m i]

end Rule30.TrackGraft
