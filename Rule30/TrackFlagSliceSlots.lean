import Rule30.TrackFlagSliceDelay

/-! Between transfer slots the raw detector's packet buffer
stays put. At each slot it consumes the scheduled physical bit
exactly on a first-row match. -/
namespace Rule30.TrackPairRead.Slice
open Rotor.Front.Pair.Compass.Pulse (Word)
open TrackFlag.Glide (P)
open TrackFlag.Slate (matchAt send Pipe)
open TrackFlag.Slate.Registers (image)
open Solo (Stamp)
set_option Elab.async false
set_option maxHeartbeats 1900000

def buffer (p : CTS.Program) (w : Word) (m r e : Nat) :=
  image (Solo.state p (feed p w m r) (last p m e-r)).buffer

def reports (p : CTS.Program) (w : Word) (m r e : Nat) :=
  Solo.hit p (feed p w m r) (last p m e-r)

variable {p : CTS.Program} {r m u v e t j : Nat} {w : Word}

theorem unique (p : CTS.Program) (m : Nat) (d : 0<e) (l : 0<j)
    (h : last p m e=last p m j) : e=j := by
  rcases Nat.lt_trichotomy e j with y|y|y
  · have := increasing p m d y;omega
  · exact y
  have := increasing p m l y;omega

theorem coast (a : Stamp p) (w : Word) (d : 0<e) (l : r≤last p m e) :
    buffer p w m r (e+1)=image (Solo.state p (feed p w m r) (last p m e-r+1)).buffer := by
  have y := increasing p m d (show e<e+1 by omega)
  apply congrArg image
  apply quiet a w m r (by omega)
  intro j f u v
  by_cases k : e<j
  · rcases Nat.eq_or_lt_of_le (show e+1≤j from k) with h|h
    · rw [←h] at v;omega
    have := increasing p m (show 0<e+1 by omega) h;omega
  by_cases b : j=e
  · rw [b] at u;omega
  have := increasing p m f (by omega : j<e);omega

theorem slot (a : Stamp p) (w : Word) (d : 0<e) (h : r+4≤first p m e) :
    (buffer p w m r (e+1),reports p w m r e)=
      send (P p) w e (buffer p w m r e) := by
  have u := immediate p m e
  have y : r+(last p m e-r)=last p m e := by omega
  rw [coast a w d (by omega),reports,Solo.sensors]
  dsimp only [Solo.sample]
  by_cases g : matchAt (P p) w e
  · have k := (wants a w m r _).mpr ⟨e,d,g,h,y⟩
    have t : feed p w m r (last p m e-r)=TrackFlag.Slate.signal e := by
      rw [feed,Fresh.fromTick,y,transfer a m d g]
    rw [if_pos k,t,send,if_pos g]
    exact TrackFlag.Slate.Registers.pushed ..
  have z : ¬(Solo.state p (feed p w m r) (last p m e-r)).third=true := by
    intro v
    obtain ⟨j,f,b,_,s⟩ := (wants a w m r _).mp v
    exact g (by rw [unique p m d f (y.symm.trans s)];exact b)
  rw [if_neg z,send,if_neg g]
  rfl

end Rule30.TrackPairRead.Slice
