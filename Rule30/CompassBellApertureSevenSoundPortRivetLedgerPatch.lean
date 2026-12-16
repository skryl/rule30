import Rule30.CompassBellApertureSevenSoundPortRivetLedgerHalves

/-! Read the whole finite seed in increasing site order. Both
halves are taken from the actual installation. The two exteriors
are fixed on every ordered input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger

def extract (x : Row) (a b : Int) := (List.range (b-a).toNat).map fun i=>x (a+↑i)
def low (n : Nat) (u v : Data) :=
  extract (compare n u v) (start n) (divide n u.length v.length)
def high (n : Nat) (u v : Data) :=
  extract (compare n u v) (divide n u.length v.length) (whole n u.length v.length)
def patch (n : Nat) (u v : Data) := low n u v++high n u v

theorem extent (n a b : Nat) :
    start n≤divide n a b ∧ divide n a b≤whole n a b ∧
    whole n a b-start n=40*↑(due (a+b) b)+1661+828*(↑a+↑b) := by
  unfold start divide whole launch origin Pin.site Pin.base Pin.hops Pin.epoch
  omega

theorem exteriors (n : Nat) (u v : Data) (l : v.count true≤u.count true) :
    Lower (compare n u v) (start n-1) 8 ∧ ∀i≥whole n u.length v.length,compare n u v i=false := by
  have a := total u v
  have z : v.length≤(inputs u v).count true := by omega
  refine ⟨?_,?_⟩
  · rw [start,Int.add_sub_cancel]
    exact (prepared n z).initial
  intro i g
  apply east
  rw [size];exact g

theorem split (n : Nat) (u v : Data) (l : u.length=v.length) :
    patch n u v=low n v v++high n u u := by
  rw [patch]
  congr 1
  · unfold low extract
    rw [l]
    apply List.map_congr_left
    intro i a
    have z := List.mem_range.mp a
    exact sameWest n u v v l _ (by rw [l];omega)
  unfold high extract
  rw [←l]
  apply List.map_congr_left
  intro i _
  exact sameEast n u v u l.symm _ (by rw [←l];omega)

def batch (h m i : Nat) :=
  List.replicate (2^h*i) true++List.replicate (2^h*(m-i)) false

theorem ones (h m i : Nat) : (batch h m i).count true=2^h*i := by
  simp [batch,List.count_replicate]

theorem fixed (h m i : Nat) (l : i≤m) : (batch h m i).length=2^h*m := by
  simp only [batch,List.length_append,List.length_replicate,←Nat.mul_add,
    Nat.add_sub_of_le l]

theorem copies (h m a b : Nat) :
    Pilot.Twins.result (source (batch h m a) (batch h m b)) (h+1)=
      (0,Pilot.Twins.tape a b) := by
  rw [rounds,ones,ones,←Pilot.Twins.cut]
  exact Pilot.Twins.passes h a b

theorem label (n h m a b : Nat) (l : b≤a) :
    Sound.alarmBit.eventually (compare n (batch h m a) (batch h m b)) ↔ a≠b := by
  rw [(ordered _ _ _ (by rw [ones,ones];exact Nat.mul_le_mul_left _ l)).1,halts,ones,ones]
  exact ⟨fun f g=>f (congrArg (2^h*·) g),fun f g=>f (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) g)⟩

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
