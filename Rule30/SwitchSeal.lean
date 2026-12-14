import Rule30.SwitchGate

/-!
A four-site check at the lower edge of each block proves that no
change on its input side can affect the unseen part of the program.
This protects all later addresses, including against substitutions
made after the first pair of writes.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Packet Plan.Packed

def Same (r : Row) (p : Int) (q : Row) (j : Int) :=
  ∀ i : Int, i<0 → r (p+i) = q (j+i)

def Sealed (w t u : Nat) :=
  ∀ a b : Fin 16,
    agree 4 (evolve (join 1 (4+w) (join 1 4 a.val u) b.val) t)
      (evolve (join 1 4 a.val u) t) = true

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
private theorem write_check : ∀ a b c d : Bool, Sealed 18 11 (guard a b c + pair d c) := by
  unfold Sealed
  decide +kernel

theorem writer_sealed (p : Card) : Sealed 18 11 (writer p) := write_check _ _ _ _

theorem reader_sealed (e : Bool) : Sealed 6 5 (reader e) := by
  unfold Sealed
  decide +revert +kernel

variable {r q : Row} {p j : Int} {w t u : Nat}

theorem Same.copy (h : Same r p q j) (k : Has q (j-w) w u) :
    Has r (p-w) w u := by
  intro i hi
  rw [k _ hi,show p-w+i=p+(↑i-w) by omega,h _ (by omega)]
  congr 1; omega

private theorem edge (fit : 2*t=w+4) (ok : Sealed w t u)
    (h : Has r (p-w) w u) {a : Fin 16} (g : Has r (p-w-4) 4 a.val) :
    Has (right r t) (p-w-4) 4 (evolve (join 1 4 a.val u) t) := by
  obtain ⟨b,hb⟩ := packed r p 4
  rw [show p-w = p-w-4+↑(4:Nat) by omega] at h
  have k : Has r (p-w-4+↑(4+w:Nat)) 4 b.val := by
    rw [show p-w-4+↑(4+w:Nat)=p by omega];exact hb
  exact convert ((g.append h).append k) (by omega) (ok _ b)

theorem Same.forward (h : Same r p q j) (fit : 2*t=w+4)
    (ok : Sealed w t u) (k : Has q (j-w) w u) :
    Same (right r t) (p-w) (right q t) (j-w) := by
  intro i hi
  by_cases lo : i < -4
  · apply Spatial.cone
    intro l hl
    rw [show p-w+i+l=p+(i+l-w) by omega,show j-w+i+l=j+(i+l-w) by omega]
    exact h _ (by omega)
  obtain ⟨a,g⟩ := packed q (j-w-4) 4
  have f : Has r (p-w-4) 4 a.val := by
    intro l hl
    rw [g l hl,show p-w-4+l=p+(↑l-w-4) by omega,h _ (by omega)]
    congr 1;omega
  let n := (i+4).toNat
  have hn : n<4 := by unfold n;omega
  have e := ((edge fit ok (h.copy k) f) n hn).symm.trans ((edge fit ok k g) n hn)
  rwa [show p-w-4+n=p-w+i by unfold n;omega,
       show j-w-4+n=j-w+i by unfold n;omega] at e

end Rule30.Switch
