import Rule30.FlareForestFirst

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

open Mill (point base)
open Center.Reverse (word)
open Mill.Socket (bare)

def tag (i : Nat) := 9+22*i

theorem location (i : Nat) : gate (tag i)+5=control i := by
  unfold gate tag control point base;omega

private theorem background : ∀ j : Fin 8,j.val≠5 →
    (176:Nat).testBit j.val=bit (18+↑j.val) := by decide +kernel

variable {p : Program} {w : Word} {i : Nat}

theorem cap (h : wired p w i) (g : ∀ j,wired p w j → i≤j) :
    Packet.Has (row p w) (gate (tag i)) 8 176 := by
  intro r a
  have y := location i
  by_cases b : r=5
  · subst r
    have z := literal p h.1
    rw [pin,if_pos h.2.2,h.2.1] at z
    rw [show gate (tag i)+↑(5:Nat)=control i by omega,z]
    decide
  rw [westBare h g (by omega) (by omega),Mill.Socket.bare,
    same (j:=18+↑r) (by unfold gate tag;omega)]
  exact background ⟨r,a⟩ b

theorem block (h : wired p w i) (g : ∀ j,wired p w j → i≤j) :
    Socket (row p w) (tag i) ∧ row p w (terminal (tag i))=true := by
  have y := location i
  have z := cap h g
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a l
    rw [westBare h g (by omega) (by omega),Mill.Socket.bare]
    exact same (by unfold gate tag;omega)
  · have f : Packet.Has (row p w) (gate (tag i)) 7 176 := fun r a => z r (by omega)
    rw [Cut.packedWord f]
  exact (z 7 (by decide)).symm.trans (by decide)

theorem steadyColumn (z : persistent p w=true) :
    Mill.Socket.Quiet (Mill.trace (row p w) 2) ∧ ¬rings (row p w) := by
  obtain ⟨i,h,g⟩ := earliest z
  obtain ⟨u,v⟩ := block h g
  refine ⟨?_,u.silent v⟩
  intro t
  rw [Mill.trace,(u.protected v t).1 2 (by unfold gate;omega),Mill.Socket.clock]
  exact same (by unfold gate tag;omega)

theorem pair (l : Aligned p) (w : Word) :
    (∃ t, Mill.double (Mill.trace (row p w) 2) t) ↔ Halts next halted (initial p w) := by
  rw [classification l]
  cases z : persistent p w
  · exact iff_of_true ⟨_,(passable z).pair.1⟩ rfl
  exact iff_of_false (fun ⟨t,a⟩ => (steadyColumn z).1.absent t a) (by decide)

theorem firstLamp (z : persistent p w=false) :
    Mill.First (fun t => Prefix.alarm.fires (run (row p w) t))
      (Intercept.tickAt (allot p w.length)+40) := by
  have y := (passable z).alarm
  rw [show Intercept.tickAt (allot p w.length)+40=Mill.event (allot p w.length)+1 by
    unfold Intercept.tickAt Mill.event;omega]
  exact ⟨(Prefix.fires _).mpr y.1,fun t h g => y.2 t h ((Prefix.fires _).mp g)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
