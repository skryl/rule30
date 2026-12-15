import Rule30.WatchHeadCanalDockTagTable
import Rule30.WatchHeadCanalDockTagLock

/-! Identify all and only the selected taps up through the first alarm,
or forever in its absence. No timing information enters the readout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

variable {s : Deck} {w : Word} {j t n : Nat}

theorem reference (g : Good s) (u t : Nat) :
    read (run (s.base u) t)=if u≤t ∧ t≤u+s.gap then due (t-u) else 0 := by
  by_cases h : t<u
  · rw [if_neg (by omega)]
    apply Classical.byContradiction
    intro e
    have p := (Edge.restored s.short (u+s.gap)).2 t (by omega) 10 (by omega)
    exact Bool.false_ne_true (p.symm.trans (needed e))
  by_cases l : t≤u+s.gap
  · rw [if_pos (by omega)]
    let i := t-u
    have p := ((s.opening u).run i).higher (s.gap+1-i)
    have e : Fast.Top (run (s.base u) t) 1 (Ray.walk s.start i >>> (s.gap+1-i)) := by
      intro j
      have f := p j
      rw [frame,←run_add,show u+i=t by unfold i;omega,
        show -↑s.gap+↑(s.gap+1-i:Nat)+↑j+↑i=(1:Int)+↑j by unfold i;omega] at f
      exact f
    rw [top e]
    have a := scanned (show scan s.gap (s.gap+1) 0 s.start=true from g) i (by unfold i;omega)
    rwa [Nat.add_zero,show s.gap-(s.gap+1-i-1)=t-u by unfold i;omega] at a
  rw [if_neg (by omega),show t=u+s.gap+(t-(u+s.gap+1)+1) by omega,run_add,s.restored,clear]

def Waiting (x : Row) (t : Nat) := ∀ i<t, ¬detector.fires (run x i)

theorem before (p : Covered s w.length) (q : Waiting (s.board n w) t)
    (h : Grid.First w j) : t≤time n w.length+offset j := by
  apply Nat.le_of_not_gt
  intro e
  exact q _ e ((p.works n w (Nat.le_refl _)).2.2.2.1 _ h)

theorem observed (g : Good s) (p : Covered s w.length) (q : Waiting (s.board n w) t) :
    read (run (s.board n w) t)=
      if time n w.length≤t ∧ t≤time n w.length+s.gap then due (t-time n w.length) else 0 := by
  rw [←reference g]
  by_cases e : true∈w
  · obtain ⟨i,h⟩ := (Grid.occurs w).mp e
    have a := before p q h
    have v := (s.tuned n w p (Grid.readyAt h) h.hit.2).after t
    exact same (fun i l => v.2 _ (by omega))
  rw [s.same n w e]

def Complete (s : Deck) (m : Nat) := Good s ∧ Covered s m ∧
  (m=2 ∧ s.gap=432 ∨ m=3 ∧ s.gap=28080)

theorem pair : Complete Two.deck 2 := ⟨two,Two.covered,Or.inl ⟨rfl,rfl⟩⟩
theorem triple : Complete Three.deck 3 := ⟨three,Three.covered,Or.inr ⟨rfl,rfl⟩⟩

theorem located (g : Complete s w.length) (q : Waiting (s.board n w) t)
    (h : read (run (s.board n w) t)≠0) :
    ∃ j, j<w.length ∧ t=time n w.length+offset j := by
  rw [observed g.1 g.2.1 q] at h
  split at h
  · rename_i l
    unfold due at h
    have a := g.2.2
    split at h
    · exact ⟨0,by omega,by rw [show offset 0=0 by decide];omega⟩
    split at h
    · exact ⟨1,by omega,by rw [show offset 1=432 by decide];omega⟩
    split at h
    · exact ⟨2,by omega,by rw [show offset 2=28080 by decide];omega⟩
    contradiction
  contradiction

theorem arrived (g : Complete s w.length) (q : Waiting (s.board n w) t)
    (e : t=time n w.length+offset j) : Grid.ready w j := by
  intro i h
  have a := before g.2.1 q h
  by_cases r : j≤i
  · exact r
  have := later (by omega : i<j)
  omega

theorem visit (g : Complete s w.length) (l : j<w.length) (h : Grid.ready w j) :
    sample (run (s.board n w) (time n w.length+offset j))=some (address j,w[j]) := by
  have p := s.tuned n w g.2.1 h l
  have r := g.2.1 _ l
  have f : due (offset j)=address j := by
    have := g.2.2
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> decide
  have a : address j≠0 := by unfold address;omega
  have v : time n w.length≤time n w.length+offset j ∧
      time n w.length+offset j≤time n w.length+s.gap := by have := r.bound;omega
  rw [sample,observed g.1 g.2.1 (show Waiting _ _ from p.before),if_pos v,
    Nat.add_sub_cancel_left,f,if_neg a,p.literal r,Bool.not_not]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
