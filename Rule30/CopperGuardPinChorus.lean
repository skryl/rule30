import Rule30.CopperGuardPinOnce
import Rule30.CopperGuardPostChorus
/-! Different public deadlines force distinct Pin installations,
even across different source programs and inputs. -/
namespace Rule30.Copper.GuardPin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Penta

variable {x : Row} {A B : Int} {H K t u : Nat}

theorem east (g : Pin.Port x A) (h : Pin.Port x B) (l : A<B) : False := by
  have a := full g (s:=A-9) (by omega)
  by_cases v : A≤B-9
  · exact pure h.1 a v
  have z : ∀d : Fin 8,¬∀i : Fin 9,
      template ↑i.val=template (↑i.val-(↑d.val+1)) := by decide +kernel
  let d : Fin 8 := ⟨(B-A-1).toNat,by omega⟩
  have e : (d.val : Int)+1=B-A := by dsimp [d];omega
  have b := full h (s:=A-9) (by omega)
  apply z d
  intro i
  have y := a.2 (A-9+↑i.val) (by omega) (by omega)
  rw [b.2 _ (by omega) (by omega),show A-9+↑i.val-(A-9)=↑i.val by omega,
    show A-9+↑i.val-(B-9)=↑i.val-(↑d.val+1) by omega] at y
  exact y.symm

theorem unique (g : Pin.Port (run x t) A) (h : Pin.Port (run x u) B) :
    t=u ∧ A=B := by
  obtain rfl := uniqueTime g h
  refine ⟨rfl,?_⟩
  rcases Int.lt_trichotomy A B with v|v|v
  · exact False.elim (east g h v)
  · exact v
  exact False.elim (east h g v)

theorem sameDeadline (r : Chorus.Slot H t) (s : Chorus.Slot K u)
    (g : Pin.Port (run x t) (Chorus.place H t))
    (h : Pin.Port (run x u) (Chorus.place K u)) :
    Chorus.deadline H=Chorus.deadline K := by
  obtain ⟨a,b⟩ := unique g h
  rw [←r.aligned,←s.aligned,b,a]

theorem separate {x y : Row} {i j : Int} (r : Chorus.Slot H t) (s : Chorus.Slot K u)
    (l : Chorus.deadline H≠Chorus.deadline K) :
    Chorus.mount H x t i≠Chorus.mount K y u j := by
  intro e
  apply l
  refine sameDeadline r s (Chorus.Slot.cover x i) ?_
  rw [e]
  exact Chorus.Slot.cover y j

theorem consecutive (p q : Two.CM.Table) (a b : Two.CM.State) (j r s : Nat) (l : r≤s) :
    Chorus.installationAt p a j r ≠ Chorus.installationAt q b (j+1) s := by
  apply separate (GuardPost.schedule p a j r).2 (GuardPost.schedule q b (j+1) s).2
  exact Nat.ne_of_lt (Chorus.increasing j l)

end Rule30.Copper.GuardPin
