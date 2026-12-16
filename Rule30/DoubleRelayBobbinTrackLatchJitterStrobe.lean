import Rule30.DoubleRelayBobbinTrackLatchJitterRead
import Rule30.DoubleRelayBobbinTrackLatchStrobeGuardRun

/-! Adapt the rounded one-integer receiver to sample dates. In every
merged interval the valuation is fixed by its opening date, even if
arbitrarily many intermediate strobes have disappeared. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Read
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (strobes)
open Strobe (received)
open Strobe.Guard (refresh)
set_option Elab.async false

def update (s t : Nat) :=
  let n := measure s t
  let d := Missing.valuation n
  if refresh n then pack (d+4) t else pack (d-3) (reference s)

def state (g : Nat → Nat) : Nat → Nat
  | 0 => pack 282 (g 0)
  | i+1 => update (state g i) (g (i+1))

def hits (g : Nat → Nat) (i : Nat) := Strobe.classify (measure (state g i) (g (i+1)))

def exponent (p : CTS.Program) (w : Word) (r : Nat → Nat) (e i : Nat) :=
  level p r e i+(if (line p w (r i)).headD false then 1 else 3)

def radius (p : CTS.Program) (r : Nat → Nat) (e i : Nat) :=
  if i<2 then 282 else level p r e (i-21)-2

def Accurate (p : CTS.Program) (w : Word) (r : Nat → Nat) (a e : Nat) (g : Nat → Nat) :=
  ∀i,Close (radius p r e i) (received p w r a e i) (g i)

variable {p : CTS.Program} {w : Word} {r g : Nat → Nat} {a e i j d : Nat}

theorem limits (p : CTS.Program) (w : Word) (r : Nat → Nat) (e i : Nat) :
    level p r e i+1≤exponent p w r e i ∧ exponent p w r e i≤level p r e i+3 := by
  unfold exponent
  split <;> omega

theorem monotone (b : ∀i,r i<r (i+1)) (h : 284≤Missing.rank p) (l : j≤i) :
    radius p r e j≤radius p r e i := by
  have := Missing.ordered b _ _ (show j-21≤i-21 by omega)
  unfold radius level
  split <;> split <;> omega

theorem signal (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e : Nat) (l : j≤i) :
    ∃m,received p w r a e (i+1)=received p w r a e j+
      2^(exponent p w r e j)*(2*m+1) := by
  have d := Nat.lt_of_le_of_lt (Missing.ordered b _ _ l) (b i)
  obtain ⟨m,u⟩ := Missing.merged p w false (r j) (r (i+1)) d live
  change strobes p w (r (i+1))-strobes p w (r j) =
    2^(Missing.rank p+3*r j)*(Missing.base false ((line p w (r j)).headD false)+16*m) at u
  have v := Strobe.Cache.compare p w b a e l
  rw [u,←Nat.mul_assoc,←Nat.pow_add,←Nat.add_assoc] at v
  suffices t : ∃n,received p w r a e (i+1)-received p w r a e j=
      2^(exponent p w r e j)*(2*n+1) by
    obtain ⟨n,z⟩ := t
    have : 0<2^(exponent p w r e j)*(2*n+1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    exact ⟨n,by omega⟩
  rw [v,exponent,Nat.pow_add 2 (level p r e j)]
  simp only [Nat.mul_assoc]
  unfold level Missing.base
  cases (line p w (r j)).headD false
  · refine ⟨m+1,congrArg (Nat.mul (2^(e+Missing.rank p+3*r j))) ?_⟩
    change 24+16*m=8*(2*(m+1)+1)
    omega
  refine ⟨4*m+5,congrArg (Nat.mul (2^(e+Missing.rank p+3*r j))) ?_⟩
  change 22+16*m=2*(2*(4*m+5)+1)
  omega

theorem measured (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1))
    (h : 284≤Missing.rank p) (z : Accurate p w r a e g)
    (l : j≤i) (u : d+3≤exponent p w r e j) (v : radius p r e (i+1)≤d) :
    measure (pack d (g j)) (g (i+1))=received p w r a e (i+1)-received p w r a e j ∧
    Missing.valuation (measure (pack d (g j)) (g (i+1)))=exponent p w r e j := by
  obtain ⟨m,t⟩ := signal live b a e l
  have x := weaken (z j) (Nat.le_trans (monotone b h (Nat.le_succ_of_le l)) v)
  have y := weaken (z (i+1)) v
  have c := round x y (by omega) (by
    rw [t,Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 u) _)
  rw [c,t,Nat.add_sub_cancel_left,Missing.odd _ _ (by omega)]
  exact ⟨rfl,rfl⟩

theorem spans {P v : Word} {H : Prop} (h : Emitter P v H) {k t : Nat} (l : k<t)
    (e : Nat) (f : refresh (2^e*(strobes (table P) (Weave.input v) t -
      strobes (table P) (Weave.input v) k))=true) : k+3≤t := by
  apply Nat.le_of_not_lt
  intro d
  have c : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  have w := Strobe.width h k
  obtain ⟨m,g⟩ := Strobe.partial_gap c l e (by omega)
  rw [refresh,Bool.or_eq_true,Bool.and_eq_true,Strobe.classified] at f
  rcases f with ⟨u,_,x⟩ | ⟨x,_⟩
  · exact Strobe.too_short _ _ _ _ _ w (by omega) (by omega) g x
  obtain ⟨u,q⟩ := Option.isSome_iff_exists.mp x
  exact Strobe.too_short _ _ _ _ _ w (by omega) (by omega) g (Strobe.parsed_match _ q)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Read
