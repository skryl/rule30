import Rule30.BobbinOrbitArchive

/-!
Each prior record can be targeted separately in the static readout.
A change on its central ray flips the stored logical high without
changing any older record, the active glyph, or the eastern endpoint.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly.Home (period)
open HiddenTile.Holly.Home.Hub (replace)
open Quad.Command.BobbinStation.Flight (Blank)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 480000

def flip (k i : Nat) :=
  replace (register k) (location k i+2) (!register k (location k i+2))

variable {k i : Nat}

theorem previous (l : i<k) :
    ticket (register (k+1)) (k+1) i=ticket (register k) k i := by
  rw [archived (show i<k+1 by omega),archived l]

theorem reprint :
    ticket (register (k+1)) (k+1) k=issue (row false) k ∧
    (ticket (register (k+1)) (k+1) k=Y ↔ k%3=2) := by
  rw [archived (show k<k+1 by omega)]
  exact ⟨rfl,(returning k).2⟩

theorem independent (l : i<k) (w : i%3=2) :
    let z := flip k i
    Last z (endSite k) ∧ glyph z=letter k ∧
    (∀ j<i,ticket z k j=ticket (register k) k j) ∧
    ticket (register k) k i=Y ∧ slice z k i 2428=false ∧ ticket z k i≠Y := by
  let z := flip k i
  have e (j : Int) (h : j≠location k i+2) : z j=register k j := by
    unfold z flip
    rw [replace,if_neg h]
  have u := whereSlot l
  have g : Last z (endSite k) :=
    ⟨(e _ (by omega)).trans (measured k).1,fun _ p =>
      (e _ (by omega)).trans ((measured _).2 _ p)⟩
  have d : Rightmost (register k) z (2428+↑(lag k i)) := by
    rw [show (2428:Int)+↑(lag k i)=location k i+2 by unfold location;omega]
    refine ⟨?_,fun j h => (e j (by omega)).symm⟩
    unfold z flip
    rw [replace,if_pos rfl]
    cases register k (location k i+2) <;> decide
  have t : ticket (register k) k i=Y := (archived l).trans ((returning i).2.mpr w)
  have a := (toggles (measured k).2 g.2 d).1
  change slice (register k) k i 2428≠slice z k i 2428 at a
  have b : slice (register k) k i 2428=true := by
    simp only [ticket,printout,Y,List.cons.injEq] at t
    exact t.2.2.1
  rw [b] at a
  have c : slice z k i 2428=false := by simpa using a
  refine ⟨g,?_,?_,t,c,?_⟩
  · change glyph z=_
    rw [glyph,e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega)]
    exact (returning k).1
  · intro j hj
    have h := whereSlot (show j<k by omega)
    rw [archived (show j<k by omega)]
    apply archiveLocal (by omega) g.2
    intro a ha
    apply e
    unfold location at *
    omega
  change ticket z k i≠Y
  simp [ticket,printout,c,Y]

theorem reload (k : Nat) :
    At (seed 0 false) (mark 0 k+5*(k/3)) 4
      (glyph (register k)++records (register k) k k) := by
  have h := entire k (measured k)
  have e := population (x:=register k) (k:=k) (fun _ l => archived l) (Nat.le_refl k)
  rw [tape,indexEnd,e] at h
  rw [e]
  exact turn _ h

theorem changedLength (k : Nat) :
    (tape (register k) (endSite k)).length=5*(k/3+1) := by
  have h := entire k (measured k)
  have d := (live 0 k).2
  rw [←h.2,d,count _ (length _),size,stride,Nat.zero_add]

end Rule30.ForwardLoom.Bobbin.Orbit
