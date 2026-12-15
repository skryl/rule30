import Rule30.ForwardLoomHistorySimulation

/-! A finite comparison strip suffices when its right end is
supplied as the last one. -/
namespace Rule30.ForwardLoom.Duel.Layout
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Prefix (End)

variable {p : CTS.Program} (s z : Layout p) {t u e f k i j : Nat} {r : Int}

theorem pinned (h : End (run (s.start e) t) r) : r=ridge p+(↑t-s.offset) :=
  h.unique (s.edge e t)

theorem bandPhase (h : End (run (s.start e) t) r) (g : End (run (z.start f) u) r)
    (eq : ∀ l,0≤l → l≤r → run (s.start e) t l=run (z.start f) u l)
    (base : ↑s.ticks≤s.tap) (a : k≤s.address) (b : k≤z.address) :
    ((seed p).P*e+t)%2^k=((seed p).P*f+u)%2^k := by
  have m := s.pinned h
  have n := z.pinned g
  have d : ↑t-s.offset=↑u-z.offset := by omega
  apply (seed p).sameResidue
  intro v hv
  have l := (seed p).decreasing (by omega : k<s.address+1)
  have y := (seed p).decreasing (by omega : k<z.address+1)
  rw [←s.upper _ _ _ (by omega),←z.upper _ _ _ (by omega),←d]
  by_cases j : v+(↑t-s.offset)≤r
  · exact eq _ (by dsimp [tap] at base;dsimp [offset,shift,origin];omega) j
  rw [h.2 _ (by omega),g.2 _ (by omega)]

theorem bandDigits (h : End (run (s.start e) t) r) (g : End (run (z.start f) u) r)
    (eq : ∀ l,0≤l → l≤r → run (s.start e) t l=run (z.start f) u l)
    (base : ↑s.ticks≤s.tap) (a : k≤s.address) (b : k≤z.address)
    (v : s.offset=↑s.ticks-↑i) (w : z.offset=↑z.ticks-↑j)
    (l : 2^k ∣ (seed p).P*e+s.ticks) (d : 2^k ∣ (seed p).P*f+z.ticks) :
    i%2^k=j%2^k := by
  have m := s.pinned h
  have n := z.pinned g
  rw [v] at m
  rw [w] at n
  have q := s.bandPhase z h g eq base a b
  have r : ((seed p).P*e+t+i+((seed p).P*f+z.ticks))%2^k=
      ((seed p).P*f+u+j+((seed p).P*e+s.ticks))%2^k := by
    apply congrArg (·%2^k)
    omega
  obtain ⟨_,l⟩ := l
  obtain ⟨_,d⟩ := d
  rw [l,d,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    ←Nat.mod_add_mod _ (2^k) i,q,Nat.mod_add_mod] at r
  exact History.cancel (Nat.two_pow_pos _) r

end Rule30.ForwardLoom.Duel.Layout
