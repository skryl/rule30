import Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckSwap

/-!
The two upstream latches are closed before the strip swap.
The third station acquires the donor's burst by a direct cone
argument. The receiver needs no indication of the intervention.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Deck
open Payload (Burst offer)

def channel (n m c : Nat) (b : Bool) (v w : Stream) (k : Nat) :=
  Payload.Cut.wire (swap n m c b v w) (station n m c k)

variable {n m c k t g : Nat} {b : Bool} {v w : Stream}

theorem upstream (a : ready n m c b v) (w : Stream) (l : k≤1) :
    Burst (channel n m c b v w k) m v (2*c*k) := by
  have h := burst a (show k≤2 by omega)
  have p : 11*(2*c*k)+Payload.span m≤meet m c := by
    have f : k=0 ∨ k=1 := by omega
    unfold Payload.span meet delay
    rcases f with e|e <;> rw [e] <;> omega
  constructor
  · intro t e
    rw [channel,Payload.Cut.wire,swap,Guard.splice,if_pos (by omega)]
    exact h.before _ e
  intro t e u
  rw [channel,Payload.Cut.wire,swap,Guard.splice,if_pos (by omega)]
  exact h.during t e u

theorem downstream (a : ready n m c b v) (e : ready n m c b w)
    (l : t<delay c*2+Payload.span m) :
    channel n m c b v w 2 t=lanes n m c b w 2 t := by
  rw [channel,Payload.Cut.wire,swap,Guard.splice,lanes,Payload.lane]
  split
  · rename_i h
    have p := a.1
    unfold room at p
    unfold meet delay at h
    have q : Payload.port n m+↑t<station n m c 2 := by unfold station delay;omega
    rw [Payload.outside (Echo.blank a.1 b v) t _ q,Payload.outside (Echo.blank e.1 b w) t _ q]
  rename_i h
  conv => rhs;rw [show t=meet m c+(t-meet m c) by omega,run_add]
  apply light_cone
  intro i p _
  rw [replacement,if_pos (by unfold station at p;unfold top;omega)]

theorem received (a : ready n m c b v) (e : ready n m c b w) :
    Burst (channel n m c b v w 2) m w (2*c*2) := by
  have h := burst e (k:=2) (by decide)
  have p := arrival c 2
  constructor
  · intro t l
    rw [downstream a e (by omega)]
    exact h.before _ l
  intro t l u
  rw [downstream a e (by omega)]
  exact h.during _ l u

theorem parse (a : ready n m c b v) (e : ready n m c b w) (g : Nat) :
    decode (channel n m c b v w 0) (channel n m c b v w 1) (channel n m c b v w 2) g
      (turn c b (11*g)) =
        if g<phase m c then want c m b v g else want c m b w g := by
  have f (i : Nat) : packet (channel n m c b v w 0) i=offer m v 0 i := by
    rw [packet,(upstream a w (k:=0) (by decide)).packets,Nat.mul_zero]
  have h (i : Nat) : packet (channel n m c b v w 1) i=offer m v (2*c) i := by
    rw [packet,(upstream a w (k:=1) (by decide)).packets,Nat.mul_one]
  have k (i : Nat) : packet (channel n m c b v w 2) i=offer m w (4*c) i := by
    rw [packet,(received a e).packets,show 2*c*2=4*c by omega]
  have z : closed (channel n m c b v w 1) g=decide (2*c+2*m<g) := by
    rw [closed,(upstream a w (k:=1) (by decide)).seal,Nat.mul_one]
  rw [decode,padFlag,f,h,k,f,h,z,h,offer_some,offer_some,offer_some]
  have p := a.1
  unfold room at p
  split
  · rename_i d
    unfold phase at d
    rw [←content a,decode,padFlag,packet_zero a,packet_one a,packet_two a,packet_zero a,
      packet_one a,closed_one a,packet_one a,offer_some,offer_some,offer_some]
    have u (x : Stream) : offer m x (4*c) (g+1)=none := by rw [offer,if_neg (by omega)]
    rw [u v,u w]
  rename_i d
  unfold phase at d
  rw [←content e,decode,padFlag,packet_zero e,packet_one e,packet_two e,packet_zero e,
    packet_one e,closed_one e,packet_one e,offer_some,offer_some,offer_some]
  have u (x : Stream) : offer m x 0 g=none := by rw [offer,if_neg (by omega)]
  have y (x : Stream) : offer m x (2*c) g=none := by rw [offer,if_neg (by omega)]
  rw [u v,u w,y v,y w]

theorem swap_report (a : ready n m c b v) (e : ready n m c b w) (h : active m c b t) :
    report (feed (swap n m c b v w) n m c) t=
      if t<11*phase m c then report (feed (run (board n m c b v)) n m c) t
      else report (feed (run (board n m c b w)) n m c) t := by
  rw [all_ticks a h,all_ticks e h]
  by_cases p : t%11=0
  · rw [if_pos p,if_pos p]
    obtain ⟨g,rfl⟩ : ∃g,t=11*g := ⟨t/11,by omega⟩
    rw [boundary_report (timely a.1 v w h),show 11*g/11=g by omega]
    change some (decode (channel n m c b v w 0) (channel n m c b v w 1)
      (channel n m c b v w 2) _ _)=_
    rw [parse a e]
    by_cases u : g<phase m c
    · rw [if_pos u,if_pos (by omega)]
    rw [if_neg u,if_neg (by omega)]
  rw [if_neg p,if_neg p,ite_self,report,timely a.1 v w h _ (Nat.le_refl _),Payload.pulse,if_neg p]
  by_cases u : t%11=1 <;> simp [u]

end Deck

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
