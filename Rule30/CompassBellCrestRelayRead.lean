import Rule30.CompassBellCrestRelayPin

/-!
At every live visit to phase one the value of the same physical cell
is the complement of the actual source head. The alarm is watching
continuously, independently of these observation times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (Active atStep target)

def Before (w : Word) (j : Nat) := ∀ i<j, ¬target.marked (atStep w i)

def Form (w : Word) := ∃ b v c, w=tape b v c

theorem ready (w : Word) : Armed (board w) (site 0) := by
  have h := (selected w 0 (Nat.zero_le _) (fun _ l => by omega)).armed
  rw [Nat.add_zero,anchor,show 11*size w=link 0 (size w) by unfold link;omega] at h
  exact h.chain

theorem earlier {w : Word} {j k : Nat} (h : Before w j) (a : FirstMark w k) : j≤k := by
  by_cases l : k<j
  · exact False.elim (h k l a.2)
  omega

theorem checked {w : Word} {k : Nat} (g : Form w) (e : Before w (3*k+1)) :
    let x := code.row w
    let y := run x (listen k)
    run x (listen k-1) 12=true ∧ Contact y (y 12) ∧
    (y 12=false ↔ target.marked (atStep w (3*k+1))) := by
  dsimp only
  rw [encoded]
  obtain ⟨b,v,c,rfl⟩ := g
  rcases alternatives b (v++[c]) with ⟨p,h⟩|⟨i,h⟩
  · subst b
    obtain ⟨u,r⟩ := waiting (ready _) k (fun t _ a => silent v c h ⟨t,a⟩)
    rw [r.raw]
    exact ⟨u,r,iff_of_false (by decide) (endless v c h _).2⟩
  have m := generated b v c h
  have d := earlier e m
  by_cases p : k=v.length+1+i
  · subst k
    obtain ⟨u,r⟩ := (called b v c h).transmit ((copied b v c i).mpr h.1) (by omega)
    rw [r.raw]
    exact ⟨u,r,iff_of_true rfl m.2⟩
  have f := fired b v c h
  obtain ⟨u,r⟩ := waiting (ready _) k
    (fun t l => f.2 t (by unfold listen at l;omega))
  rw [r.raw]
  exact ⟨u,r,iff_of_false (by decide) (m.1 _ (by omega)).2⟩

theorem wire {w : Word} {k : Nat} (g : Form w) (e : Before w (3*k+1)) :
    let y := run (code.row w) (listen k)
    first (force y false) 18 ∧ ∀ t<29, ¬lit (run (force y true) t) :=
  (checked g e).2.1.intervention

theorem readout {w : Word} {k : Nat} (g : Form w) (e : Before w (3*k+1)) :
    let y := run (code.row w) (listen k)
    first y 18 ↔ target.marked (atStep w (3*k+1)) := by
  obtain ⟨_,h,q⟩ := checked g e
  dsimp only at h q ⊢
  rw [←q]
  generalize run (code.row w) (listen k) 12=b at h ⊢
  cases b
  · exact iff_of_true h.lit rfl
  exact iff_of_false (fun f => h.dark _ (by decide) f.1) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
