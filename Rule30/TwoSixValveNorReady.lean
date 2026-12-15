import Rule30.TwoSixValveNorRaw

/-!
The scanner has reached every used tap before a checkpoint
is read. The spare ticks cover relocation within the line.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)

def Ready (s : Board) (n b : Nat) :=
  ∃ z, Track.Found s n z ∧ z.now+Track.distance z≤b

variable {s : Board} {n i r m d a b : Nat}

theorem Form.Run.ready {e : Form} (h : Calibrated s) (l : r<i) (g : e.Safe i)
    (t : Form.Run s r e i a b) (w : ∃ x y, e=.gate x y) :
    Ready s (i+e.width) b := by
  obtain ⟨x,y,rfl⟩ := w
  obtain ⟨_,_,_,_,z⟩ := t
  have vw := g.2.up (Nat.le_add_right i x.width)
  have u := z.answer h (by omega : r<i+x.width+y.width)
    (Nat.lt_of_lt_of_le g.1.wire (Nat.le_add_right ..)) vw.wire
  rw [width,show i+(x.width+y.width+2)=i+x.width+y.width+2 by omega]
  exact u.ready

theorem Block.Run.ready {f : Nat → Form} (h : Calibrated s) (g : Block.Safe r i f n)
    (t : Block.Run s r i f a n b) (k : 0<n) : Ready s (Block.limit i f n) b := by
  cases t with
  | nil => omega
  | @more n t b _ y =>
    have q := Block.lower i f n
    exact y.ready h (Nat.lt_of_lt_of_le g.ref q) ((g.source n (by omega)).up q)
      (g.root n (by omega))

theorem Layer.Run.ready {p : Layer} {z : Layout} (h : Calibrated s)
    (e : z.Valid) (t : Layer.Run s z p a b) (k : 0<p.size) :
    Ready s (p.next z).top b :=
  Block.Run.ready h (p.safe e) t k

namespace Register

theorem Launch.ready {w : List Bool} (h : Calibrated s) (t : Launch s w m d n b) :
    Ready s (place m d n).top b := by
  obtain ⟨_,_,_,r,y⟩ := t
  cases y with
  | start => exact r.ready h (blank_valid ..) (by exact Nat.zero_lt_one)
  | @more n _ _ _ y =>
    exact y.ready h (valid m d n) (by simp only [layer,size,start];omega)

def High (s : Board) (m d n b : Nat) :=
  ∃ z, Track.Found s (place m d n).top z ∧ z.now+Track.distance z≤b ∧
    Track.raw s z b ((place m d n).get (alarm m))=true

theorem Launch.high {p : Ray.Table m} {e : Log.Entry m} (h : Calibrated s)
    (t : Launch s (key p e) m e.2.length n b) :
    High s m e.2.length n b ↔ flag s m e.2.length n b=true := by
  rw [flag,bit,t.reference h,Bool.xor_false]
  have q (z : Track.Line) (f : Track.Found s (place m e.2.length n).top z) :
      Track.raw s z b ((place m e.2.length n).get (alarm m))=
      cell s b ((place m e.2.length n).get (alarm m)) := by
    rw [Track.raw,f.taps h ((valid ..).get _)]
    rfl
  constructor
  · rintro ⟨z,f,_,g⟩
    exact (q z f).symm.trans g
  intro g
  obtain ⟨z,f,l⟩ := t.ready h
  exact ⟨z,f,l,(q z f).trans g⟩

end Register
end Rule30.Two.Six.Valve.Nor
