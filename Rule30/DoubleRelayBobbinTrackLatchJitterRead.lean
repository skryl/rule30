import Rule30.DoubleRelayBobbinTrackLatchJitter

/-! Autonomous adaptation from the retained launch dates. The input is
one noisy, unlabelled timestamp at a time. The state is one integer.
The function radius below occurs only in the accuracy hypothesis. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter
open HiddenTile.Ivy.Fifo (Word line)
open Interval (received decode)
set_option Elab.async false

def update (s t : Nat) :=
  let g := measure s t
  let d := Missing.valuation g
  if (decode g).isSome then pack (d+57) t else pack (d-3) (reference s)

def state (g : Nat → Nat) : Nat → Nat
  | 0 => pack 281 (g 0)
  | i+1 => update (state g i) (g (i+1))

def hits (g : Nat → Nat) (i : Nat) :=
  ((decode (measure (state g i) (g (i+1)))).map Interval.test).getD false

def level (p : CTS.Program) (r : Nat → Nat) (e i : Nat) := e+Missing.rank p+3*r i
def radius (p : CTS.Program) (r : Nat → Nat) (e i : Nat) :=
  if i<2 then 281 else level p r e (i-20)-3

def Accurate (p : CTS.Program) (w : Word) (r : Nat → Nat) (a e : Nat) (g : Nat → Nat) :=
  ∀i,Close (radius p r e i) (received p w r a e i) (g i)

variable {p : CTS.Program} {w : Word} {r g : Nat → Nat} {a e i j d : Nat}

theorem monotone (b : ∀i,r i<r (i+1)) (h : 284≤Missing.rank p) (l : j≤i) :
    radius p r e j≤radius p r e i := by
  have := Missing.ordered b _ _ (show j-20≤i-20 by omega)
  unfold radius level
  split <;> split <;> omega

theorem interval (p : CTS.Program) (w : Word) (b : ∀i,r i<r (i+1)) (a e : Nat) (l : j≤i) :
    received p w r a e (i+1)-received p w r a e j =
      2^e*(TrackClock.starts p w (r (i+1))-TrackClock.starts p w (r j)) := by
  obtain ⟨u,y⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le l)
  have k := Interval.interval p w b a e j u
  rw [←y] at k
  exact k

theorem signal (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e : Nat) (l : j≤i) :
    ∃m,received p w r a e (i+1)=received p w r a e j+
      2^(level p r e j)*(2*m+1) := by
  have d := Nat.lt_of_le_of_lt (Missing.ordered b _ _ l) (b i)
  obtain ⟨m,u⟩ := Missing.launch p w (r j) (r (i+1)) d live
  have v := interval p w b a e l
  rw [u,←Nat.mul_assoc,←Nat.pow_add,←Nat.add_assoc] at v
  suffices t : ∃n,received p w r a e (i+1)-received p w r a e j=
      2^(level p r e j)*(2*n+1) by
    obtain ⟨n,z⟩ := t
    have : 0<2^(level p r e j)*(2*n+1) := Nat.mul_pos (Nat.two_pow_pos (level p r e j)) (Nat.succ_pos (2*n))
    exact ⟨n,by omega⟩
  rw [v]
  unfold level
  split
  · exact ⟨4*m,by rw [show 1+8*m=2*(4*m)+1 by omega]⟩
  exact ⟨4*m+1,by rw [show 3+8*m=2*(4*m+1)+1 by omega]⟩

theorem measured (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1))
    (h : 284≤Missing.rank p) (z : Accurate p w r a e g)
    (l : j≤i) (u : d+3≤level p r e j) (v : radius p r e (i+1)≤d) :
    measure (pack d (g j)) (g (i+1))=received p w r a e (i+1)-received p w r a e j ∧
    Missing.valuation (measure (pack d (g j)) (g (i+1)))=level p r e j := by
  obtain ⟨m,t⟩ := signal live b a e l
  have x := weaken (z j) (Nat.le_trans (monotone b h (Nat.le_succ_of_le l)) v)
  have y := weaken (z (i+1)) v
  have w := round x y (by omega) (by
    rw [t,Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 u) _)
  rw [w,t,Nat.add_sub_cancel_left,Missing.odd _ _ (by omega)]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter
