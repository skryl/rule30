import Rule30.PentaTollEastStrikeGridFifoCadenceHorizon

/-! Each of the two infinite reference rows has an ultimately periodic
eastern tail of plain records. An eligible high at any finite time on
either one produces permanent alarms on arbitrarily large looping
inputs. Conversely, silence on them is equivalent to silence within
the entire initial common cone on every compiled input. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
open DoubleRelay.Bobbin
open TrackLyric.Half (stem)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

/-- Compute a site using enough plain records to include it. -/
def reference (d : Nat) : Row := fun j =>
  (install gate 0 7).row (head (stem (j.toNat+1)) d) j

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem far (j : Int) (l : j.toNat≤rank p s) :
    reference (Startup.pad p s) j=(Probe.fixedBoard p s).x j := by
  have h : j.toNat+1≤2^rank p s := by
    have : rank p s<2^rank p s := Nat.lt_two_pow_self
    omega
  have a := headPrefix Track.Latch.Fixed.P (shared p s (j.toNat+1) (Nat.succ_pos _) h)
  dsimp only [reference,Probe.fixedBoard,board,image]
  apply agree (head (stem (j.toNat+1)) (Startup.pad p s)) _ _ (List.prefix_refl _) a j
  rw [headLength,TrackLyric.Half.span,TrackLyric.Half.base,Startup.exactStride]
  omega

theorem common :
    matchCone (Probe.fixedBoard p s).x (reference (Startup.pad p s)) (border p s) := by
  intro t i h
  apply light_cone
  intro j _ l
  obtain ⟨u,a,e,b⟩ := replica p s loop j.toNat
  rw [e,far _ _ j a]
  exact b 0 j (by omega)

theorem extend (q : Fin 2 → Two.Instr (Fin 2)) (d : Nat) (h : d=2 ∨ d=6) (m : Nat) :
    ∃u : Two.Config (Fin 2), Startup.pad q u=d ∧ m≤rank q u ∧
      matchCone (Probe.fixedBoard q u).x (reference d) m := by
  obtain ⟨u,e,a⟩ := realize q m d h
  refine ⟨u,e,a,?_⟩
  intro t i b
  rw [←e]
  apply common
  rw [width]
  have : rank q u<2^rank q u := Nat.lt_two_pow_self
  omega

def silent := ∀d,d=2 ∨ d=6 → ∀k,k%14=5 → pickup (reference d) k=false

theorem characterization :
    silent ↔ ∀{m} (q : Fin m → Two.Instr (Fin m)) u k,k%14=5 →
      524288*k+69276<border q u → pickup (Probe.fixedBoard q u).x k=false := by
  constructor
  · intro h m q u k a b
    exact (common q u _ 168 (by omega)).trans (h _ (Startup.either q u) k a)
  intro h d a k g
  obtain ⟨u,e,b,_⟩ := extend loop d a (524288*k+69277)
  have l : 524288*k+69276<border loop u := by
    rw [width]
    have : rank loop u<2^rank loop u := Nat.lt_two_pow_self
    omega
  rw [←e]
  exact (common loop u _ 168 (by omega)).symm.trans (h loop u k g l)

theorem counterexamples (d k : Nat) (h : d=2 ∨ d=6) (g : k%14=5)
    (b : pickup (reference d) k=true) (m : Nat) :
    ∃u : Two.Config (Fin 2), m≤rank loop u ∧ ¬Halts (Two.step loop) (Two.stopped loop) u ∧
      ∀cut,∃t,cut≤t ∧ Plate.alarm.fires (run (Probe.fixedBoard loop u).x t) := by
  obtain ⟨u,_,a,e⟩ := extend loop d h (m+524288*k+69277)
  refine ⟨u,by omega,divergent u,fun cut => ?_⟩
  apply (receiving Track.Latch.Fixed.P (Track.Latch.Fixed.word loop u) cut).mpr
  exact ⟨k,g,(e (524288*k+69108) 168 (by omega)).trans b⟩

theorem required (sound : ∀u, Plate.alarm.eventually (Probe.fixedBoard loop u).x →
    Halts (Two.step loop) (Two.stopped loop) u) : silent := by
  intro d h k g
  apply Bool.eq_false_iff.mpr
  intro b
  obtain ⟨u,_,e,f⟩ := counterexamples d k h g b 0
  obtain ⟨t,_,z⟩ := f 0
  exact e (sound u ⟨t,z⟩)

theorem concrete (d : Nat) (h : d=2 ∨ d=6) (k : Nat) (l : k≤23) :
    pickup (reference d) k=pickup (Startup.control d) k := by
  obtain ⟨u,e,_,a⟩ := extend loop d h (524288*k+69277)
  have b := Startup.common loop u k l
  rw [e] at b
  exact (a (524288*k+69108) 168 (by omega)).symm.trans b

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
