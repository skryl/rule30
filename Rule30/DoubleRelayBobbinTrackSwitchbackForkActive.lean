import Rule30.DoubleRelayBobbinTrackSwitchbackForkEdit
import Rule30.DoubleRelayBobbinTrackPostResume

/-! During each quiet stretch every half-command exchanges two labels.
An arbitrarily long succession of these exchanges gives a finite witness
against every proposed moving period, even after a delayed installation. -/
namespace Rule30.TrackChime.Switchback.Fork
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}
open DoubleRelay.Bobbin.Track.Post.Resume (skew)

def twist : Nat → Row → Row
  | 0,y => y
  | n+1,y => tape .hold (twist n y)

theorem double (n : Nat) (y : Row) : pause n y=twist (2*n) y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pause,ih,Nat.mul_succ,twist,twist]

theorem identical (n : Nat) (y : Row) (j : Int) (u : j<0) (l : -j≤20541*↑n) :
    twist (n+1) y j=twist n y j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [twist,twist]
    apply same _ u
    intro k a g
    simp only [cost] at a
    exact ih _ g (by omega)

theorem twistStep (a : Ready x (twist (n+1) y) (saved b)) :
    Ready (run x 20541) (twist n y) (saved (!b)) := by
  have q := applied (o:=.hold) a
  rw [(steps b).2.2.2.2.2] at q
  exact q

theorem switch (a : Ready x (twist (n+1) y) (saved b)) :
    x 4≠run x 20541 4 := by
  have q : ∀b,4<Holly.Home.Sixteen.span (saved b) := by decide +kernel
  have r : ∀b,(code (saved b)).testBit 4≠(code (saved (!b))).testBit 4 := by decide +kernel
  have u := a.word _ (q _)
  have v := (twistStep a).word _ (q _)
  intro h
  exact r b (u.trans (h.trans v.symm))

theorem alternate {R : Nat} (e : R=20541) (a : Ready x (twist n y) (saved b)) (l : m<n) :
    run x (R*m) 4≠run x (R*m+R) 4 := by
  induction m generalizing x n b with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_zero,Nat.zero_add,e]
      exact switch a
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have r := twistStep a
      rw [←e] at r
      rw [Nat.mul_succ,Nat.add_comm _ R,Nat.add_assoc R,run_add,run_add]
      exact ih r (by omega)

theorem localBreak (p : Nat) (l : 0<p) (a : Ready x (pause (p+1) y) (saved b)) :
    ¬∀j≥(-41082*(p:Int)-41082),Ruler.frame x (41082*p) j=x j := by
  intro f
  rw [double,show 2*(p+1)=2*p+1+1 by omega] at a
  have h := alternate rfl a (show 2*p+1<2*p+1+1 by omega)
  have eq (u : Nat) (g : u≤41082) :
      run x (41082*p+u) 4=run x u (4-↑(41082*p:Nat)) := by
    have r := Ruler.same f u (4-↑(41082*p:Nat)-↑u) (by omega)
    rw [←Ruler.add,Ruler.frame,Ruler.frame,
      show (4:Int)-↑(41082*p:Nat)-↑u+↑(41082*p+u:Nat)=4 by omega,Int.sub_add_cancel] at r
    exact r
  apply h
  rw [show 20541*(2*p+1)=41082*p+20541 by omega,Nat.add_assoc,eq _ (by omega),
    eq _ (by omega),run_add]
  apply light_cone
  intro j lo hi
  have u : j<0 := by omega
  exact (a.base j u).trans ((identical _ y j u (by omega)).trans ((twistStep a).base j u).symm)

theorem witness (a : Open id 0 x true) (p : Nat) (l : 0<p) :
    let t := origin id 0 true (p+1)
    ¬∀j≥(-41082*(p:Int)-41082-↑t),Ruler.frame x p j=x j := by
  intro t f
  have u := Cycle.returns p f 41082
  rw [Nat.mul_comm p] at u
  have q := service (follow a (p+1))
  rw [Nat.zero_add] at q
  apply localBreak p l q
  intro j h
  rw [skew]
  exact light_cone (fun _ g _ => u _ (by unfold t;omega))

end Rule30.TrackChime.Switchback.Fork
