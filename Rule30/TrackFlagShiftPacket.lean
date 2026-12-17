import Rule30.TrackFlagSlateResult

/-! A straight-line implementation of the raw packet layer.
Multipliers here are small constants only. Lane selection uses
shifts, low masks and two binary orders of magnitude. -/
namespace Rule30.TrackFlag.Slate.Shift
set_option Elab.async false
set_option maxHeartbeats 2700000

def clip (x k : Nat) := x &&& ((1 <<< k)-1)
def logSide (e : Nat) := ((e.log2 >>> 4).log2) >>> 1
def raw (e : Nat) :=
  let d := logSide e
  clip (e >>> (4+2*d)) (3*(1 <<< (2*d)))
def query (e : Nat) := clip (raw e) (3*(1 <<< (logSide e)))

def frame (d x k : Nat) :=
  let n := 1 <<< d
  let i := clip k d
  let z := x >>> ((3*(k >>> d)) <<< d)
  let a := clip z (3*n)
  let b := clip (z >>> (3*n)) (3*n)
  let f := (decide (i=0)).toNat+2*(decide (k=0)).toNat+
    4*(decide (k+1=(1 <<< (2*d)))).toNat
  clip a 3+8*(clip ((a >>> 3) >>> (3*i)) 3+8*(clip (b >>> (3*i)) 3+8*f))

def bit (e : Nat) :=
  let d := logSide e
  let i := clip e (4+2*d)
  let y := frame d (raw e) (i >>> 4)
  decide (clip (y >>> (15-clip i 4)) 1=1)

theorem clipped (x k : Nat) : clip x k=x%2^k := by
  rw [clip,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

theorem scale (e : Nat) : logSide e=order e := by
  simp only [logSide,Nat.shiftRight_eq_div_pow,order]

theorem double (d : Nat) : 2^(2*d)=2^d*2^d := by
  rw [show 2*d=d+d by omega,Nat.pow_add]

theorem rawCorrect (e : Nat) : raw e=ticket e := by
  simp only [raw,scale,clipped,Nat.shiftRight_eq_div_pow,ticket,exponent,power,
    Nat.one_shiftLeft,←Nat.pow_mul,Nat.mul_assoc,side]
  rw [double]

theorem queryCorrect (e : Nat) : query e=ask e := by
  rw [query,clipped,rawCorrect,scale,Nat.one_shiftLeft,ask,power]
  rfl

theorem lane (d x k : Nat) :
    x >>> ((3*(k >>> d)) <<< d)=x/radix (2^d)^(k/2^d) := by
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,power,←Nat.pow_mul]
  rw [Nat.mul_right_comm]

theorem frameCorrect (d x k : Nat) : frame d x k=packet (2^d) x k := by
  dsimp only [frame]
  rw [lane]
  simp only [packet,header,upper,lower,flags,clipped,Nat.one_shiftLeft,
    Nat.shiftRight_eq_div_pow,double,power,show ∀i,2^(3*i)=8^i from fun i => by
      rw [Nat.pow_mul]]

theorem bitCorrect (e : Nat) : bit e=signal e := by
  simp only [bit,frameCorrect,clipped,rawCorrect,scale,Nat.shiftRight_eq_div_pow,
    signal,wire,pull,exponent,side]

end Rule30.TrackFlag.Slate.Shift
