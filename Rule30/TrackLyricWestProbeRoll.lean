import Rule30.TrackLyricWestProbeBuffer

/-! A visit updates the delay from the observed window. Its next
expiration contains exactly the requested new time interval. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1300

variable {p : CTS.Program} {q n m d s j i b : Nat} {f : Nat → Pair} {v : Slice}

theorem waitUntil (h : walker p f s b j=some ⟨n,d,v⟩)
    (r : tracks p f (s+j) n q v) (a : radius p n≤q+d) :
    walker p f s b (j+d)=some (full p f (s+(j+d)) n) := by
  induction d generalizing j v q with
  | zero =>
    rw [Nat.add_zero,h,latest r a]
    rfl
  | succ d ih =>
    have g (z : Pair) : take p z (some ⟨n,d+1,v⟩)=some ⟨n,d,store (radius p n) z v⟩ := by
      simp [take,poll,load]
    have y := capture (clip r) (Nat.min_le_right ..) n
    rw [show j+(d+1)=j+1+d by omega]
    apply ih (q:=min q (radius p n)+1) (v:=store (radius p n) (f (s+j+1)) v)
    · rw [walker,h,g]
    · rw [←Nat.add_assoc];exact y
    omega

theorem nextAt (h : walker p f s b j=some (full p f (s+j) n))
    (r : radius p n≤s+j) (e : changeAt p n (slice p f (s+j) n)=some (m,d))
    (a : radius p m≤radius p n+d) (g : 0<d) :
    walker p f s b (j+d)=some (full p f (s+(j+d)) m) := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [show j+(d+1)=j+1+d by omega]
    have u := capture (present p f (s+j) n) (Nat.le_refl _) m
    apply waitUntil (q:=radius p n+1) (v:=store (radius p m) (f (s+j+1)) (back p f (s+j) n))
    · rw [walker,h]
      simp [take,poll,full,rewind p f (s+j) n r,e,load]
    · rw [←Nat.add_assoc]
      exact u
    omega

def pulse (p : CTS.Program) (f : Nat → Pair) (s b j : Nat) :=
  walker p f s b j≠none ∧ walker p f s b (j+1)=none

theorem stopAt (h : walker p f s b j=some (full p f (s+j) n))
    (r : radius p n≤s+j) (e : changeAt p n (slice p f (s+j) n)=none) :
    pulse p f s b j := by
  rw [pulse,walker,h]
  simp [take,poll,full,rewind p f (s+j) n r,e]

theorem off (h : walker p f s b j=none) (a : j≤i) : walker p f s b i=none := by
  induction a with
  | refl => exact h
  | step _ ih => rw [walker,ih,take]

theorem since (h : walker p f s b j≠none) (g : pulse p f s b i) : j≤i :=
  Nat.le_of_not_gt (fun a => h (off g.2 a))

theorem once (h : pulse p f s b j) (g : pulse p f s b i) : j=i :=
  Nat.le_antisymm (since h.1 g) (since g.1 h)

end Rule30.TrackLyric.West.Probe
