import Rule30.WatchVaultLasting

/-!
Direct coordinates for an edit on any odd visit of the infinite
loop. Both the delay and the distance to the later visit are free.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

theorem decisive {x : Nat} (h : Slot.zero.pattern.has x) (d k n : Nat) :
    let c := invert d
    let z := looping c x
    let t := (2*k+1)*c.ticks
    let w := (2*k+1)*c.span
    let cut := t+(30*c.increments+224)
    let movedBy := w+(12*c.increments+72)
    let y := Watched.flip (run z cut) (36-↑movedBy)
    run z cut (36-↑movedBy)=true ∧
    run y 150 (36-↑(movedBy+60))=false ∧
    Record (frame z (t+(c.ticks+n*c.ticks)) (w+(c.span+n*c.span))) c (decide (n%2=1)) ∧
    Record (frame y (524+n*c.ticks) (movedBy+(192+n*c.span))) c (!(decide (n%2=1))) := by
  let c := invert d
  have a := again (cs:=[c]) (by simp) h (2*k+1)
  have z : travel [c]=c.span ∧ duration [c]=c.ticks := by
    rw [(sizes c []).1,(sizes c []).2]
    exact ⟨rfl,rfl⟩
  have p : (state [c] Slot.zero (2*k+1)).bit=true := by
    rw [iteration,decide_eq_true (by omega : (2*k+1)%2=1)]
    rfl
  have f := lasting a.1 p d n
  have g : frame (looping c x) ((2*k+1)*c.ticks) ((2*k+1)*c.span)=
      looping c (data [c] x (2*k+1)) := by
    simpa only [looping,rounds,offset,z.1,z.2] using a.2
  dsimp only at f ⊢
  rw [←g,frames,framed_flip,frames] at f
  have q (r : Row) (i j l : Nat) : frame (shift i r) j l=frame r j (i+l) := by
    rw [frame,frame,moved,shifts]
  rw [q,q] at f
  exact f

end Rule30.Watched.Control.Motion.Vault
