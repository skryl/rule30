import Rule30.TrackLyricWestProbeRefresh

/-! A rolling buffer. Between visits the controller retains only the
end address, a decreasing delay, and the indicated finite suffix of
raw pairs. It receives neither a clock nor the current head index. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1300

structure Buffer where
  endAt : Nat
  left : Nat
  data : Slice

def reverse (r : Nat) (v : Slice) : Slice := fun j => if j≤r then v (r-j) else blank
def store (r : Nat) (z : Pair) (v : Slice) : Slice
  | 0 => z
  | i+1 => if i+1≤r then v i else blank
def poll (p : CTS.Program) (a : Buffer) : Option (Nat × Nat) :=
  if a.left=0 then changeAt p a.endAt (reverse (radius p a.endAt) a.data)
  else some (a.endAt,a.left)
def load (p : CTS.Program) (z : Pair) (a : Buffer) (next : Nat × Nat) : Buffer :=
  ⟨next.1,next.2-1,store (radius p next.1) z a.data⟩
def take (p : CTS.Program) (z : Pair) : Option Buffer → Option Buffer
  | none => none
  | some a => (poll p a).map (load p z a)
def back (p : CTS.Program) (f : Nat → Pair) (t n : Nat) : Slice :=
  fun i => if i≤radius p n then f (t-i) else blank
def full (p : CTS.Program) (f : Nat → Pair) (t n : Nat) : Buffer :=
  ⟨n,0,back p f t n⟩

def walker (p : CTS.Program) (f : Nat → Pair) (s n : Nat) : Nat → Option Buffer
  | 0 => some (full p f s n)
  | j+1 => take p (f (s+j+1)) (walker p f s n j)

def tracks (p : CTS.Program) (f : Nat → Pair) (t n q : Nat) (v : Slice) :=
  (∀i,i≤radius p n → i≤q → v i=f (t-i)) ∧ (∀i,radius p n<i → v i=blank)

variable {p : CTS.Program} {t q n m d s j : Nat} {f : Nat → Pair} {v : Slice}

theorem present (p : CTS.Program) (f : Nat → Pair) (t n : Nat) :
    tracks p f t n (radius p n) (back p f t n) := by
  exact ⟨fun i l _ => if_pos l,fun i l => if_neg (by omega)⟩

theorem latest (b : tracks p f t n q v) (a : radius p n≤q) :
    v=back p f t n := by
  funext i
  rw [back]
  split
  · exact b.1 _ (by assumption) (by omega)
  exact b.2 i (by omega)

theorem capture (b : tracks p f t n q v) (a : q≤radius p n) (m : Nat) :
    tracks p f (t+1) m (q+1) (store (radius p m) (f (t+1)) v) := by
  constructor
  · intro i l h
    cases i with
    | zero => rfl
    | succ i => rw [store,if_pos l,b.1 i (by omega) (by omega),Nat.succ_sub_succ_eq_sub]
  intro i l
  cases i with
  | zero => omega
  | succ i => rw [store,if_neg (by omega)]

theorem clip (b : tracks p f t n q v) :
    tracks p f t n (min q (radius p n)) v :=
  ⟨fun i l h => b.1 i l (by omega),b.2⟩

theorem rewind (p : CTS.Program) (f : Nat → Pair) (t n : Nat) (a : radius p n≤t) :
    reverse (radius p n) (back p f t n)=slice p f t n := by
  funext i
  rw [reverse,slice,recent,back]
  split
  · rw [if_pos (by omega),show t-(radius p n-i)=t-radius p n+i by omega]
  rfl

end Rule30.TrackLyric.West.Probe
