import Rule30.DoubleRelayBobbinTrackHeddleHarvestContact

/-! A common streaming test for the first and second sweep ends,
given only the enabled digits after the two-bit frame. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Packet
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (east : Row)

def past (x : Nat → Row) (n : Nat) :=
  (List.range n).map (fun k => x (date k) 5)

/-- The second original pair always wrote one packet. The first
packet contributes a surviving writer precisely when one of the
first two digits is high. Each surviving writer issues one unique
high and one final low, whatever its phase. -/
def done (i : Nat) (w : List Bool) :=
  w.count true=i*(1+(w.take 2).count true) ∧ w.getLast?=some false ∧ w.reverse[1]?=some true

instance (i : Nat) (w : List Bool) : Decidable (done i w) := by
  unfold done
  infer_instance

theorem frame (a b : Bool) :
    run (board east a b) 1 5=true ∧ run (board east a b) 12 5=false := by
  have p := sample (held east a b) (Settle.launched ..).2
  rw [show 1=11*0+1 by decide,show 12=11*1+1 by decide,
    p 0 (by decide),p 1 (by decide)]
  cases a <;> cases b <;> decide +kernel

theorem editFrame :
    event east 1 5=true ∧ event east 12 5=false := by
  rw [early _ _ (by decide),early _ _ (by decide)]
  exact frame east false false

private def model (a b : Bool) (n : Nat) :=
  (List.range n).map fun k => (state a b (4+k)).tape.head?.getD false

private def shifted (n : Nat) :=
  (List.range n).map fun k => (altered k).tape.head?.getD false

private theorem checked :
    ∀a b : Bool,∀n : Fin 12,∀i : Fin 3,0<i.val →
      n.val≤(first a b).length+(second a b).length →
      (done i.val (model a b n.val) ↔ 4+n.val=CTS.horizon (start a b) (1+i.val)) := by
  decide +kernel

theorem readEnds (a b : Bool) (n i : Nat)
    (l : 4+n≤CTS.horizon (start a b) 3) (p : 1≤i) (q : i≤2) :
    done i (past (run (board east a b)) n) ↔
    4+n=CTS.horizon (start a b) (1+i) := by
  have e : past (run (board east a b)) n=model a b n := by
    unfold past model
    apply List.map_congr_left
    intro k u
    have b0 := List.mem_range.mp u
    rw [(sweeps east a b k (by omega)).1]
    rfl
  rw [e]
  have g := passes a b
  exact checked a b ⟨n,by omega⟩ ⟨i,by omega⟩ p
    (show n≤(first a b).length+(second a b).length by omega)

private theorem intervened :
    ∀n : Fin 15,∀i : Fin 6,0<i.val →
      (done i.val (shifted n.val) ↔ n.val=1+CTS.horizon changed i.val) := by
  decide +kernel

theorem editEnds (n i : Nat) (l : n≤14) (p : 1≤i) (q : i≤5) :
    done i (past (event east) n) ↔ n=1+CTS.horizon changed i := by
  have e : past (event east) n=shifted n := by
    unfold past shifted
    apply List.map_congr_left
    intro k u
    have b0 := List.mem_range.mp u
    rw [edited east k (by omega)]
    rfl
  rw [e]
  exact intervened ⟨n,by omega⟩ ⟨i,by omega⟩ p

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
