import Rule30.ForwardLoomForgeRelay
import Rule30.ForwardLoomForgeCode

/-! The raw head alternates between at most two fixed sites.
Both positions are functions of the tape length alone. -/
namespace Rule30.ForwardLoom.Forge

def head (n i : Nat) := port (-↑n)+offset n i

theorem seat (n i : Nat) :
    head n i= -272*↑n ∨ head n i= -272*↑n-64 := by
  unfold head offset port
  split <;> omega

theorem loadPins {s : Line} {k n i : Nat} {p : Int} {b : Bool}
    (h : s (↑k-p)=load n i b) :
    let q := port p+offset n i
    let x := run (row s) (period*k)
    let z := run x 9
    x (q-9)=slot i ∧ x (q-3)=(!b) ∧ run x 7 q=b ∧
      z q=(slot i && b) ∧ z (q+2)=b ∧ z (q+6)=b ∧ decode z q=issue (slot i) b := by
  dsimp only
  rw [←run_add]
  unfold load at h
  unfold offset
  split at h
  · rename_i e
    rw [if_pos e,show port p+ -64=port p-64 by omega]
    have l : i%2=1 := (of_decide_eq_true e).2
    rw [show slot i=false by simp [slot,l],show port p-64-9=port p-73 by omega,
      show port p-64-3=port p-67 by omega,show port p-64+2=port p-62 by omega,
      show port p-64+6=port p-58 by omega]
    obtain ⟨r,u,v⟩ := enter h
    obtain ⟨g,a,m,b⟩ := send h
    exact ⟨r,u,v,g,a,m,b⟩
  rename_i e
  rw [if_neg e,Int.add_zero]
  obtain ⟨r,u,v⟩ := opening h
  exact ⟨r,u,v,(write h).1,(write h).2.1,copy h⟩

theorem sender (w : Word) (i : Nat) (l : i<w.length) :
    let q := head w.length i
    let x := run (board w) (period*i)
    let z := run x 9
    x (q-9)=slot i ∧ x (q-3)=(!w[i]) ∧ run x 7 q=w[i] ∧
      z q=(slot i && w[i]) ∧ z (q+2)=w[i] ∧ z (q+6)=w[i] ∧
      decode z q=emitted (epoch w i) := by
  have e := present _ _ _ (List.getElem?_eq_getElem l)
  rw [e]
  apply loadPins (p:= -↑w.length) (k:=i)
  rw [show ↑i- -↑w.length=↑w.length+↑i by omega,loaded w i l]

end Rule30.ForwardLoom.Forge
