import Rule30.TrackFlagSoloMessages

/-! A straight-line clock for one sensor. The fixed parameter b
is the base-two logarithm of the strobe period. There is no loop,
table lookup, input, observer state or trial verification here. -/
namespace Rule30.TrackPairRead.Solo
open TrackFlag
open TrackFlag.Glide (P)
open TrackFlag.Walk (epoch edge)
open TrackFlag.Slate.Shift (logSide strobe)
set_option Elab.async false
set_option maxHeartbeats 2400000

def distanceAt (e : Nat) := 6*(e+1)+2*(2-logSide e%4)

def address (b t : Nat) : Int :=
  let e := Slate.Shift.epoch b t
  let a := Slate.Shift.start b e
  let m := distanceAt e
  let n := t-(a+m+1)
  let j := 2*distanceAt (e+1)-2*m
  let k := if Slate.Shift.on b e ∧ a-3≤t then 1 else 0
  let u := !decide (Slate.Shift.on b e) || Slate.Shift.bit e
  let r := if u=false ∧ 5≤n then n-1 else n
  ↑t-2-↑(2*m+min j (k+r))

theorem clock (b t : Nat) :
    let q := 2^b
    let e := (t/q).log2/16-1
    let a := q*Walk.Feed.phase q e
    let k := if Slate.enabled q e ∧ a-3≤t then 1 else 0
    let u := !decide (Slate.enabled q e) || Slate.signal e
    address b t=↑t-2-↑(depth e+min (jump e) (k+advance u (t-(a+span e+1)))) := by
  simp only [address,distanceAt,Slate.Shift.scale,Slate.Shift.tick,Slate.Shift.startCorrect,
    Slate.Shift.check,Slate.Shift.bitCorrect]
  rfl

theorem addressCorrect (p : CTS.Program) : address (strobe p)=path p := by
  funext t
  have y := clock (strobe p) t
  dsimp only at y
  rw [←Slate.Shift.strobeCorrect] at y
  exact y

theorem bounded (p : CTS.Program) (t : Nat) :
    -36-↑(t.log2:Nat)≤address (strobe p) t-↑t ∧ address (strobe p) t-↑t≤ -14 := by
  have a := Short.ascending (Nat.div_le_self t (P p))
  have b := distance (epoch p t)
  have c := small (epoch p t)
  have d : 16*epoch p t≤t.log2 := by unfold epoch;omega
  have z : 12*(epoch p t+1)≤depth (epoch p t) := by unfold depth span;omega
  have z' : depth (epoch p t+1)≤12*(epoch p t+2)+8 := by
    have := small (epoch p t+1)
    unfold depth span
    omega
  rw [addressCorrect,path,level,amount]
  omega

theorem speedBound (p : CTS.Program) (t : Nat) :
    address (strobe p) (t+1)=address (strobe p) t ∨
    address (strobe p) (t+1)=address (strobe p) t+1 := by
  rw [addressCorrect];exact speed p t

theorem neverReturns (p : CTS.Program) (t u : Nat) (h : t≤u) :
    address (strobe p) u-↑u≤address (strobe p) t-↑t := by
  induction h with
  | refl => omega
  | @step u h ih =>
    have := speedBound p u
    change address (strobe p) (u+1)-↑(u+1:Nat)≤_
    omega

theorem leaves (p : CTS.Program) (e t : Nat) (h : edge p (e+1)≤t) :
    address (strobe p) t-↑t<ray e := by
  have := (Walk.reaches p e t).mp h
  have := small e
  rw [addressCorrect]
  unfold path level amount ray depth span
  omega

end Rule30.TrackPairRead.Solo
