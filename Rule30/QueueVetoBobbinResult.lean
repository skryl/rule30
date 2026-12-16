import Rule30.QueueVetoBobbinVeto

/-! Exact fixed-site detection of a third-generation Bobbin write.
The condition below is a selected command, not overall exhaustion. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192
open Watched (alarm)
open Repetition (Failed)

theorem variation {v w : Word} (h : v.length=w.length) (g : tick v=tick w) : v=w :=
  distinct h (Nat.eq_of_mul_eq_mul_left speed g)

theorem decisionCell (w : Word) (k : Nat) :
    let j := index w.length
    let x := frame (line w k) (tick w)
    let c := clock w k
    c.tap (j+1)=pin w k ∧ x (pin w k)=parity w ∧
    (∀ i v,parse c (Queue.Fast.raw program).length x i v=true ↔ j=i ∧ v=tape w) ∧
    ∃ u,tape w=(!parity w)::u := by
  exact ⟨tap_eq w k _,head w k,
    fun i v => by rw [←launch,unique _ _ _ _ _ (by omega),(front w).1],(front w).2.2⟩

theorem interval (w : Word) (k : Nat) (l : k≤size w.length) :
    let n := w.length
    commandAt w (index n)=tick w ∧
    tick w<opening n k ∧ opening n k<visit w k ∧ visit w k<trigger n k ∧
    (parity w=false → trigger n k+72<commandAt w (index n+1)) := by
  dsimp only
  refine ⟨launch w,follow w k,?_,?_,fun h => inTime w k h l⟩
  · have := (bounds w k).1
    unfold visit opening;omega
  have := (timing w k).1
  unfold trigger;omega

def writesX (w : Word) :=
  let j := index w.length
  ∃ u, (current w j).tape=true::u ∧ (current w (j+1)).tape=u++X

theorem update (w : Word) :
    let j := index w.length
    ∃ u, (current w j).tape=(!parity w)::u ∧
      (current w (j+1)).tape=if parity w then u else u++X := by
  let i := index w.length
  obtain ⟨e,_,u,t⟩ := front w
  have r : (current w i).tape=(!parity w)::u := e.trans t
  have m : HiddenTile.Ivy.Fifo.table program i=X := by
    have q : HiddenTile.Ivy.Fifo.cursor program i=⟨2,by decide⟩ := by
      apply Fin.ext;change index w.length%5=2;rw [growth];omega
    rw [HiddenTile.Ivy.Fifo.table,q];rfl
  refine ⟨u,r,?_⟩
  change HiddenTile.Ivy.Fifo.line program (input w) (i+1)=_
  rw [HiddenTile.Ivy.Fifo.tick,m,
    show HiddenTile.Ivy.Fifo.line program (input w) i=(!parity w)::u from r]
  cases parity w <;> rfl

theorem write (w : Word) : writesX w ↔ parity w=false := by
  obtain ⟨u,e,t⟩ := update w
  constructor
  · rintro ⟨v,a,_⟩
    have := (List.cons.inj (e.symm.trans a)).1
    simpa using this
  intro h
  rw [h] at e t
  exact ⟨_,e,t⟩

theorem result (w : Word) (k : Nat) :
    (alarm.eventually (row w k) ↔ writesX w) ∧
    (Failed (run (row w k)) 0 ↔ writesX w) ∧
    (writesX w → Watched.Control.First (row w k) (due w.length k)) ∧
    (¬writesX w → ∀ t,¬alarm.fires (run (row w k) t)) ∧
    (∀ t,¬alarm.fires (veto w k t)) := by
  rw [write]
  refine ⟨decision w k,heartbeat w k,report w k,fun g => never w k ?_,suppressed w k⟩
  cases a : parity w
  · exact False.elim (g a)
  rfl

end Rule30.QueueVeto.Bobbin
