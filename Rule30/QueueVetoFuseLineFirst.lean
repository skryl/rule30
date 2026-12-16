import Rule30.QueueVetoFuseLine

/-! The receiver is a temporal 010 at one stationary cell.
It is absent in the periodic background. Propagation tolerates
an arbitrary eastern continuation beyond the first pin guard. -/
namespace Rule30.QueueVeto.FuseLine
open Rotor.Front.Pair.Compass.Queue.Flare
open Drift.Meet (Sent selected pos station basePos incoming mask)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (slide slideRun slideWord)
open Mill.Socket (bare)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)
set_option maxRecDepth 4096
set_option Elab.async false
variable {x : Row} {p : Nat}

def trailer (j : Nat) := [true,true,false,false,true,false].getD j false

private theorem table : ∀ i : Fin 6,∀ z : Fin 16,
    (mask (14+i.val)).testBit z.val=true →
      z.val.testBit (2-center 9 (14+i.val)).toNat=trailer i.val := by decide +kernel

private theorem localSample (g : Contact x false) (i : Fin 6) :
    run x (14+i.val) 2=trailer i.val := by
  have a := incoming g (t:=14+i.val) (by omega)
  let d := center 9 (14+i.val)
  let y := run x (14+i.val)
  have q := table i ⟨word y d 4,Center.Reverse.short y d 4⟩ a.2
  have b := Center.word_bit y d (show (2-d).toNat<4 by unfold d center;omega)
  rw [show d+↑(2-d).toNat=2 by unfold d center;omega] at b
  exact b.symm.trans q

private theorem sampleAt (g : Sent x p) (l : 0<p) (r : Nat) (i : Fin 6) :
    run x (duration (p+r)-5+i.val) (place r)=trailer i.val := by
  have q := localSample (approach g l r) i
  rw [slideRun,←run_add,slide,show (2+(place r-2))=place r by omega,
    show duration (p+r)-19+(14+i.val)=duration (p+r)-5+i.val by unfold duration;omega] at q
  exact q

theorem endFirst {s : Int} {d : Nat} (v : 19≤d)
    (clean : ∀ t, t+5<d → ¬pulse x s t)
    (fin : ∀ i : Fin 6,run x (d-5+i.val) s=trailer i.val) : First x s d := by
  have e : run x (d-5) s=true := fin ⟨0,by decide⟩
  have f : run x (d-4) s=true := by
    rw [show d-4=d-5+1 by omega];exact fin ⟨1,by decide⟩
  have h : run x (d-3) s=false := by
    rw [show d-3=d-5+2 by omega];exact fin ⟨2,by decide⟩
  have i : run x (d-2) s=false := by
    rw [show d-2=d-5+3 by omega];exact fin ⟨3,by decide⟩
  have j : run x (d-1) s=true := by
    rw [show d-1=d-5+4 by omega];exact fin ⟨4,by decide⟩
  have m : run x d s=false := by
    rw [show d=d-5+5 by omega];exact fin ⟨5,by decide⟩
  refine ⟨⟨Nat.le_trans (by decide) v,i,j,m⟩,?_⟩
  rintro t o ⟨a,b,c,w⟩
  change t<d at o
  rcases (show t+5<d ∨ t=d-5 ∨ t=d-4 ∨ t=d-3 ∨ t=d-2 ∨ t=d-1 by omega)
      with u|rfl|rfl|rfl|rfl|rfl
  · exact clean _ u ⟨a,b,c,w⟩
  · rw [e] at w;contradiction
  · rw [f] at w;contradiction
  · rw [show d-3-2=d-5 by omega,e] at b;contradiction
  · rw [show d-2-1=d-3 by omega,h] at c;contradiction
  rw [j] at w;contradiction


theorem exactDelay (g : Sent x p) (l : 0<p) (r : Nat) :
    First x (place r) (duration (p+r)) := by
  refine endFirst (by unfold duration;omega) ?_ (sampleAt g l r)
  intro t u z
  apply quiet r t
  rw [pulse,←quietUntil g _ (by omega),←quietUntil g _ (by omega),←quietUntil g _ u]
  exact z

end Rule30.QueueVeto.FuseLine
