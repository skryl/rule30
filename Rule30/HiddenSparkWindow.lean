import Rule30.HiddenSparkStation

/-!
For each of the last eight possible approach stages, a single
known bit excludes an earlier match. The higher cells of the
moving prefix can be left unspecified.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)
open HiddenBeacon (Word)

set_option maxHeartbeats 22000000 in
theorem compact : ∀ b, ∀ t : Fin 68, ∀ i : Fin (table b t.val).count,
    let s := table b t.val
    s.bits≤s.width i.val ∧ s.value i.val%2^s.bits=s.low := by
  decide +kernel

def expected (b c : Bool) (t : Nat) (k : Int) :=
  if k<0 then lane c t k else (table b t).low.testBit k.toNat

def offset (d t : Nat) : Int := 1+10*↑d-↑t

set_option maxHeartbeats 16000000 in
theorem miss : ∀ d : Fin 8, ∀ t : Fin 68, ∀ b c : Bool, -6≤offset d.val t.val →
    (d.val≠7 ∨ t.val≠50) → ¬∀ i : Fin 7,
      offset d.val t.val+↑i.val<(table b t.val).bits →
        expected b c t.val (offset d.val t.val+↑i.val) = (51:Nat).testBit i.val := by
  decide +kernel

variable {x : Row} {a : Data} {j k : Int} {t : Nat} {b : Bool}

theorem known (h : Cold x j a t) (u : (table b t).On x j)
    (r : t<68) (l : -6≤k) (m : k<(table b t).bits) :
    x (j+k)=expected b (tags a (-1)) t k := by
  rw [expected]
  split
  · rw [h _ (by omega),show j+k-j=k by omega,braid,show k/26= -1 by omega]
  obtain ⟨i,hi,v⟩ := u
  obtain ⟨p,q⟩ := compact b ⟨t,r⟩ ⟨i,hi⟩
  dsimp only at p q
  have z := v.trim p q k.toNat (by omega)
  rwa [show (↑k.toNat:Int)=k by omega] at z

theorem excludes (h : Cold x j a t) (u : (table b t).On x j)
    (r : t<68) (d : Fin 8) (e : d.val≠7 ∨ t≠50) :
    ¬Word x (j+offset d.val t) := by
  intro s
  by_cases lo : -6≤offset d.val t
  · apply miss d ⟨t,r⟩ b (tags a (-1)) lo e
    intro i p
    dsimp only at p ⊢
    have z := s i.val i.isLt
    rwa [Int.add_assoc,known h u r (by omega) p] at z
  apply HiddenBeacon.quiet (tags a) t (offset d.val t)
  intro i l
  have z := s i l
  rwa [h _ (by omega),show j+offset d.val t+↑i-j=offset d.val t+↑i by omega] at z

end Rule30.HiddenSpark
