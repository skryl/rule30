import Rule30.CompassSieveCapture

/-!
A finite piece of an ordinary Queue execution survives intact
if the cut is two taps beyond its final written extent. This uses
the actual commands, with pop, search and restore witnesses.
The statement is independent of the choice of cyclic tag system.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

namespace Path
open Abacus (Word)
open Queue
open Queue.Station (Travel Same)

def state (p : CTS.Program) (j : Nat) (w : Word) : CTS.Config p := ⟨Queue.phase p j,w⟩

def word (p : CTS.Program) (j : Nat) (w : Word) (m : Nat) :=
  (iterateSource CTS.next (state p j w) m).tape

theorem next (p : CTS.Program) (j : Nat) (b : Bool) (w : Word) :
    CTS.next (state p j (b::w))=state p (j+3) (w++production p j b) := by
  have h : ((⟨((Queue.phase p j).val+1)%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size))=
      Queue.phase p (j+3) := Fin.ext (rotation ..)
  rw [state,CTS.next,state]
  simp only [h]
  cases b <;> simp [production]

theorem more (p : CTS.Program) (j : Nat) (b : Bool) (w : Word) (m : Nat) :
    word p j (b::w) (m+1)=word p (j+3) (w++production p j b) m := by
  rw [word,iterateSource,next]
  rfl

theorem length (p : CTS.Program) (j : Nat) (w : Word) (m : Nat) :
    w.length≤m+(word p j w m).length := by
  induction m generalizing j w with
  | zero => exact Nat.le_of_eq (Nat.zero_add _).symm
  | succ m ih =>
    cases w with
    | nil => simp
    | cons b w =>
      have g := ih (j+3) (w++production p j b)
      rw [List.length_append] at g
      rw [more,List.length_cons]
      omega

theorem traverse {p : CTS.Program} {j h m : Nat} {w v : Word} {x : Row}
    (a : Same (panel p) h x (install p j w))
    (r : word p j w m=v) (g : ∀ i<m, word p j w i≠[])
    (l : j+3*(m+v.length)+2≤h) :
    ∃ t, Travel p x m t ∧
      Same (panel p) h ((panel p).after x t) (install p (j+3*m) v) ∧
      launch j w+t=launch (j+3*m) v := by
  induction m generalizing j w x with
  | zero =>
    change w=v at r
    subst w
    exact ⟨0,.start,by simpa [Panel.origin] using a,by simp⟩
  | succ m ih =>
    cases w with
    | nil => exact False.elim (g 0 (by omega) rfl)
    | cons b w =>
      have d := length p j (b::w) (m+1)
      rw [r,List.length_cons] at d
      rw [more] at r
      have l' : limit (j+3) w+2≤h := by unfold limit;omega
      obtain ⟨c,e⟩ := Same.command a l'
      obtain ⟨t,y,z,f⟩ := ih e r (fun i h => by rw [←more];exact g _ (by omega)) (by omega)
      rw [show j+3*(m+1)=j+3+3*m by omega]
      exact ⟨_,.next c y,by rw [Panel.plus];exact z,
        by rw [←Nat.add_assoc,(crossed ..).2,f]⟩

theorem drains {p : CTS.Program} {j h m : Nat} {w : Word} {x : Row}
    (a : Same (panel p) h x (install p j w))
    (r : word p j w m=[]) (g : ∀ i<m, word p j w i≠[])
    (l : j+3*m+2≤h) :
    ∃ t, Travel p x m t ∧
      Event p.size (data p).length ((panel p).after x t) true (skip (j+3*m) false) ∧
      launch j w+t=2^(j+3*m) := by
  obtain ⟨t,y,z,f⟩ := traverse a r g l
  rw [vacant] at f
  exact ⟨t,y,Same.finish z l,f⟩

end Path

end Rule30.Rotor.Front.Pair.Compass.Sieve
