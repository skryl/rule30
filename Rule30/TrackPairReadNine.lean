import Rule30.TrackPairReadSingleShift

/-! The first pause of a trial remains at T−3. The second is at
F+1. All subsequent pauses in the same epoch are separated by a
full epoch scale E. A coast that long cannot stay dark. -/
namespace Rule30.TrackPairRead.Nine
open Single (span depth finish jump ray distance)
open TrackFlag.Walk (date edge epoch valid within growth)
open TrackFlag.Glide (P)
set_option Elab.async false
set_option maxHeartbeats 1900000

def extra (f b t : Nat) := if f<t then 1+(t-(f+1))/b else 0
def amount (p : CTS.Program) (e t : Nat) :=
  depth p e + min (jump p e)
    ((if valid p e ∧ date p e-3≤t then 1 else 0)+extra (finish p e) (edge p e) t)
def level (p : CTS.Program) (t : Nat) := amount p (epoch p t) t
def path (p : CTS.Program) (t : Nat) : Int := ↑t+1-↑(level p t)
def holds (p : CTS.Program) (t : Nat) := path p t=path p (t-1)
def view (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)

variable {p : CTS.Program} {e t b k f : Nat}

theorem room (p : CTS.Program) (e : Nat) :
    edge p e+10<date p e ∧
    depth p (e+1)+TrackFlag.Glide.Raw.gap p+40<edge p e ∧
    finish p e+25*edge p e<edge p (e+1) := by
  have := TrackFlag.Walk.period p e
  have := TrackFlag.Walk.spacious p e
  have := TrackFlag.Glide.Raw.margin p
  have := Single.small p e
  have := Single.small p (e+1)
  have g : 2*P p≤edge p e := by
    rw [Nat.mul_comm,edge]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤TrackFlag.Walk.exponent e by unfold TrackFlag.Walk.exponent;omega))
  have v : 65536≤edge p e := by
    have u : 2^16≤2^(TrackFlag.Walk.exponent e) :=
      Nat.pow_le_pow_right (by decide) (by unfold TrackFlag.Walk.exponent;omega)
    exact Nat.le_trans u (Nat.le_mul_of_pos_left _ (TrackFlag.Glide.pos p))
  rw [growth,finish,depth,span,span]
  omega

theorem block (l : f+k*b<t) (u : t≤f+(k+1)*b) :
    extra f b t=1+k := by
  rw [extra,if_pos (by omega),Nat.div_eq_of_lt_le (k:=k) (by omega) (by omega)]

theorem slice (g : 0<b) (l : f<t) :
    ∃k,f+k*b<t ∧ t≤f+(k+1)*b := by
  let k := (t-(f+1))/b
  have a : k*b≤t-(f+1) := Nat.div_mul_le_self _ _
  have h : t-(f+1)<(k+1)*b := (Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self k)
  exact ⟨k,by omega,by omega⟩

theorem early (l : t<date p e-3) : amount p e t=depth p e := by
  have d : date p e≤finish p e := Nat.le_add_right ..
  rw [amount,if_neg (fun b => Nat.not_le_of_lt l b.2),extra,if_neg (by omega)]
  simp

theorem late (l : finish p e+20*edge p e≤t) :
    amount p e t=depth p (e+1) := by
  have y := room p e
  have d := distance p e
  have b : 19≤(t-(finish p e+1))/edge p e :=
    (Nat.le_div_iff_mul_le (by omega : 0<edge p e)).mpr (by omega)
  rw [amount,extra,if_pos (by omega : finish p e<t),Nat.min_eq_left (by omega),d.2.2]

end Rule30.TrackPairRead.Nine
