import Rule30.TwoSixValveNorLoader

/-!
Preservation holds for individual physical bits, including
the reference. A single raw alarm cell suffices at each
checkpoint, with no reference comparison at readout.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
variable {s : Board} {r i x y j n m d a b : Nat}

theorem Step.kept (h : Calibrated s) (l : r<i) (u : x<i) (v : y<i)
    (e : Step s r i x y a b) (k : j<i) : cell s b j=cell s a j := by
  obtain ⟨z,f,t,p,g⟩ := e
  exact ((g.built h f (by omega) l u v).old _ k).trans (p.kept h f k)

theorem Form.Run.kept {e : Form} (h : Calibrated s) (l : r<i) (g : e.Safe i)
    (t : Form.Run s r e i a b) (k : j<i) : cell s b j=cell s a j := by
  induction e generalizing i a b with
  | tap =>
    change b=a at t
    rw [t]
  | gate u v p q =>
    obtain ⟨_,_,f,y,z⟩ := t
    have vw := g.2.up (Nat.le_add_right i u.width)
    exact (z.kept h (by omega) (Nat.lt_of_lt_of_le g.1.wire (Nat.le_add_right ..))
      vw.wire (by omega)).trans
      ((q (by omega) vw y (by omega)).trans (p l g.1 f k))

theorem Block.Run.kept {f : Nat → Form} (h : Calibrated s) (g : Block.Safe r i f n)
    (t : Block.Run s r i f a n b) (k : j<i) : cell s b j=cell s a j := by
  induction t with
  | nil => rfl
  | @more n t b _ y ih =>
    have q := Block.lower i f n
    exact (y.kept h (Nat.lt_of_lt_of_le g.ref q) ((g.source n (by omega)).up q)
      (Nat.lt_of_lt_of_le k q)).trans (ih g.truncate)

theorem Layer.Run.kept {p : Layer} {z : Layout} (h : Calibrated s)
    (e : z.Valid) (t : Layer.Run s z p a b) (k : j<z.top) : cell s b j=cell s a j :=
  Block.Run.kept h (p.safe e) t k

namespace Register

theorem Run.reference (h : Calibrated s) (t : Run s m d a n b) :
    cell s b 0=cell s a 0 := by
  induction t with
  | start => rfl
  | @more n _ _ _ y ih =>
    exact (y.kept h (valid m d n) (valid m d n).1).trans ih

theorem Launch.reference {p : Ray.Table m} {e : Log.Entry m} (h : Calibrated s)
    (t : Launch s (key p e) m e.2.length n b) : cell s b 0=false := by
  obtain ⟨u,a,l,r,y⟩ := t
  have f := (l.ready h).2.2
  rw [y.reference h,r.kept h (blank_valid ..) (blank_valid ..).1,cell,
    f _ (by unfold total skip;omega),head p e (by unfold skip;omega)]
  exact decide_eq_false (by omega)

end Register
end Rule30.Two.Six.Valve.Nor
