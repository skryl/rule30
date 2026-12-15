import Rule30.ForwardLoomHistoryWall

/-! An equality of physical rows recovers the arm placement
modulo any common power of two supported by their moving taps. -/
namespace Rule30.ForwardLoom.Duel.Layout
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Prefix (End)

variable {p : CTS.Program} (s z : Layout p) {t u e f k i j : Nat}

theorem displacement (h : run (s.start e) t=run (z.start f) u) :
    ↑t-s.offset=↑u-z.offset := by
  have g := s.edge e t
  rw [h] at g
  have r := g.unique (z.edge f u)
  omega

theorem phase (h : run (s.start e) t=run (z.start f) u) (a : k≤s.address) (b : k≤z.address) :
    ((seed p).P*e+t)%2^k=((seed p).P*f+u)%2^k := by
  apply (seed p).sameResidue
  intro r hr
  have l := (seed p).decreasing (by omega : k<s.address+1)
  have g := (seed p).decreasing (by omega : k<z.address+1)
  rw [←s.upper _ _ _ (by omega),←z.upper _ _ _ (by omega),h,displacement _ _ h]

private theorem combine {d v w a b : Nat} (pd : 0<d) (iv : d∣a) (iw : d∣b)
    (o : v+i+b=w+j+a) (e : v%d=w%d) : i%d=j%d := by
  have r := congrArg (·%d) o
  obtain ⟨_,rfl⟩ := iv
  obtain ⟨_,rfl⟩ := iw
  dsimp only at r
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,←Nat.mod_add_mod v d,e,Nat.mod_add_mod] at r
  exact History.cancel pd r

theorem tags (h : run (s.start e) t=run (z.start f) u) (a : k≤s.address) (b : k≤z.address)
    (v : s.offset=↑s.ticks-↑i) (w : z.offset=↑z.ticks-↑j)
    (l : 2^k ∣ (seed p).P*e+s.ticks) (r : 2^k ∣ (seed p).P*f+z.ticks) :
    i%2^k=j%2^k := by
  have c := displacement _ _ h
  rw [v,w] at c
  exact combine (Nat.two_pow_pos _) l r (by omega) (s.phase z h a b)

end Rule30.ForwardLoom.Duel.Layout
