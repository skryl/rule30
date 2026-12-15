import Rule30.HiddenTileRailLaunch

/-! A short period suffices for an arbitrarily long finite
program followed by permanent storage. Use the inverse 010
anchors of the entire western half-line. -/
namespace Rule30.HiddenTile.Rail
open Buffer (Command Known center boundary side field loss)
open Loop (shift)

variable {x : Row} {t : Nat}

theorem previous (p : Field (run x t) 0 0) (n u : Nat) (l : u≤t) :
    Known (shift (center n) (run x (t-u))) n u := by
  induction u with
  | zero =>
    intro i _ hi
    rw [Nat.sub_zero,shift,p _ (by unfold side at hi;omega),field,
      Int.natCast_zero,Int.sub_zero,Int.sub_zero]
    rfl
  | succ u ih =>
    apply Known.previous
    have q := ih (by omega)
    rw [show t-u=t-(u+1)+1 by omega,run] at q
    have h (y : Row) : shift (center n) (step y)=step (shift (center n) y) := by
      funext i
      unfold shift step
      rw [show i-center n-1=i-1-center n by omega,show i-center n+1=i+1-center n by omega]
    rwa [h] at q

def repeats (d : Nat) := 6*(d/17)+1
def base (d : Nat) : Int := -↑d-26*↑(repeats d)

theorem past (p : Field (run x t) 0 0) (z : t%17=0) (i : Int) (l : i<base t) :
    x i=west.read (base t-i-1).toNat := by
  let n := (-i).toNat
  have lo : boundary n≤i+center n := by
    unfold boundary Buffer.endTime Buffer.spanTime center n
    omega
  have hi : i+center n<side n t := by
    unfold side loss
    rw [z,show Buffer.cost 0=24 by rfl]
    unfold base repeats at l
    omega
  have h := previous p n t (by omega) _ lo hi
  rw [Nat.sub_self,run,shift,show i+center n-center n=i by omega,field,
    show i+center n-(center n-↑t)=i+↑t by omega] at h
  rw [show base t-i-1=0-(i-base t)-1 by omega,western _ (by omega),h,lane,lane,
    Buffer.phase,z,show (i-base t)%26=(i+↑t)%26 by unfold base;omega]
  rfl

def padding (k : Nat) := 16-k%17
def pad (rs : List Command) := rs++List.replicate (padding rs.length) Buffer.pass

theorem aligned (rs : List Command) : amount (pad rs)%17=0 := by
  unfold amount pad Buffer.duration padding
  rw [List.length_append,List.length_replicate]
  omega

theorem passes (rs : List Command) (b : Bool) :
    Buffer.applyAll b (pad rs)=Buffer.applyAll b rs := by
  rw [pad,Buffer.append,Buffer.unchanged]

theorem extent (rs : List Command) : (pad rs).length≤rs.length+16 := by
  rw [pad,List.length_append,List.length_replicate,padding]
  omega

end Rule30.HiddenTile.Rail
