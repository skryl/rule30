import Rule30.TrackFlagClusterPath

/-! The address uses the fixed strobe exponent, the fixed number
of extra clock lengths, and the ordinary tick. Its moving offset
departs at most on the scale of the corresponding iterated log. -/
namespace Rule30.TrackPairRead.Cluster
open TrackFlag.Glide (P pos)
open TrackFlag
open TrackFlag.Slate.Shift (strobe)
set_option Elab.async false
set_option maxHeartbeats 1900000

def address (b m t : Nat) : Int :=
  let q := 2^b
  if rank q m t=0 then ↑t-30 else
    let e := clock q m t
    let v := t-origin q m e
    let a := Slate.Shift.start b e
    let n := 6*(e+1)+2
    let h := v-(a+n+1)
    let k := if Slate.Shift.on b e ∧ a-3≤v then 1 else 0
    let u := !decide (Slate.Shift.on b e) || Slate.Shift.bit e
    let r := if u=false ∧ 5≤h then h-1 else h
    ↑t-2-↑(2*n+min 12 (k+r))

theorem initial (p : CTS.Program) {m t : Nat} (d : rank (P p) m t=0) :
    path p m t=↑t-30 := by
  have l := early (pos p) d
  have y := Solo.room p 1
  dsimp only [path,level]
  rw [dormant d,Solo.early (by omega),show Solo.depth 1=28 by rfl]
  omega

theorem correct (p : CTS.Program) (m : Nat) : address (strobe p) m=path p m := by
  funext t
  simp only [address,Slate.Shift.startCorrect,Slate.Shift.check,Slate.Shift.bitCorrect,
    ←Slate.Shift.strobeCorrect]
  split
  · rename_i d;exact (initial p d).symm
  rfl

theorem logStep (m t : Nat) : logs (m+1) t=(logs m t).log2 := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => exact ih t.log2

theorem scale {q m t : Nat} (v : 0<q) (h : 0<rank q m t) :
    64*group (clock q m t)≤logs (m+2) t := by
  let k := group (rank q m t)
  have u : start q m k≤t := (reached m v (groupPos _)).mpr (floor h)
  have y := range v (groupPos _) m u
  have j : 2^(64*k)≤logs (m+1) t := Nat.le_trans (Nat.le_mul_of_pos_left _ v) y
  rw [located,show m+2=m+1+1 by rfl,logStep]
  exact (raised (by have z : 0<k := groupPos _;omega : 0<64*k)).mp j

theorem bounded (p : CTS.Program) (m t : Nat) :
    -30-↑(3*logs (m+2) t/8:Nat)≤address (strobe p) m t-↑t ∧
      address (strobe p) m t-↑t≤ -30 := by
  rw [correct]
  by_cases d : rank (P p) m t=0
  · rw [initial p d];omega
  have g := scale (pos p) (Nat.pos_of_ne_zero d)
  have u := positive (P p) m t
  have k := below (clock (P p) m t)
  dsimp only [path,level,Solo.amount,Solo.depth,Solo.span,Solo.jump]
  omega

theorem speedBound (p : CTS.Program) (m t : Nat) :
    address (strobe p) m (t+1)=address (strobe p) m t ∨
      address (strobe p) m (t+1)=address (strobe p) m t+1 := by
  rw [correct];exact speed p m t

end Rule30.TrackPairRead.Cluster
