import Rule30.TrackLyricWestStationCM

/-! The whole correction table uses a single panel orbit, independent
of the input. An address i needs only 2^i sample bits. The opposite
half of the period uses their complements. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1300

def book (p : CTS.Program) (i d : Nat) :=
  column ((Queue.panel p).stream d) (time p i)

def correction (p : CTS.Program) (i n : Nat) :=
  book p i (before i n%2^i) ^^ decide ((before i n/2^i)%2=1)

theorem root (p : CTS.Program) (i d : Nat) :
    let z := (Queue.panel p).e.seed
    let r := period p*d+1
    book p i d=run z (r+time p i) r := by
  let a := Queue.panel p
  change run (a.stream d) (time p i) 0=_
  rw [a.fromSeed,←(timing p i).1]
  change Ruler.frame (Ruler.frame a.e.seed (a.P*d+1)) (time p i) (a.tap i)=_
  rw [←Ruler.add,Ruler.frame,show a.tap i+↑(a.P*d+1+time p i)=↑(a.P*d+1) by
    have := (timing p i).1;unfold a;omega]
  rfl

theorem limit (p : CTS.Program) {i d : Nat} (l : d<2^i) :
    period p*d+1+time p i<3*(period p*2^i) := by
  have b := speed p i
  have g := Nat.mul_lt_mul_of_pos_left l (positive p)
  omega

theorem shift (p : CTS.Program) (i n d : Nat) :
    book p i (n+2^i*d)=(book p i n ^^ decide (d%2=1)) := by
  let a := Queue.panel p
  have g := xor _ _ (a.periodic n i d) (time p i) 0
  rw [Ruler.origin,Ruler.origin,a.stride,Ruler.frame,Ruler.frame,
    show a.tap i+↑(time p i)=0 from (timing p i).1] at g
  exact (show ∀s t u z : Bool,(s ^^ t)=((u ^^ z) ^^ u) → s=(t ^^ z) by decide)
    _ _ _ _ g

theorem half (p : CTS.Program) (i n : Nat) :
    reference p i n=correction p i n := by
  rw [correction,←shift,Nat.mod_add_div]
  rfl

theorem readings (p : CTS.Program) (k : Nat) :
    2^(3*k+1)+2^(3*k+2)=6*8^k ∧
    ∀i d,i≤3*k+2 → d<2^i → period p*d+1+time p i<12*period p*8^k := by
  constructor
  · rw [Nat.pow_succ,Nat.pow_succ _ (3*k+1),Nat.pow_succ,Nat.pow_mul,show (2:Nat)^3=8 by rfl]
    omega
  intro i d h l
  apply Nat.lt_of_lt_of_le (limit p l)
  have m := Nat.mul_le_mul_left (period p) (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^3=8 by rfl,show 2^2=4 by rfl,←Nat.mul_assoc] at m
  rw [Nat.mul_assoc 12]
  omega

end Rule30.TrackLyric.West.Station
