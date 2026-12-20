import Rule30.GridRevisitOdometerStation

/-!
Three editable pins J, H, M route E to the same nonlinear output in
two ways. The central input of the last update is essential precisely
when M and E differ. Both the ordinary result and the diagnostic on
the earlier controller are established on actual Rule 30 rows.
-/
namespace Rule30.Grid.Revisit.Meter.Receiver.Fork
open HiddenTile
open HiddenFollow.Loop.Refire (East Pulse)
open HiddenFollow.Loop.Refire.Station
open Ruler (frame)
open Buffer (idlePair)

def pins (j h m : Bool) := 16+j.toNat+2*h.toNat+4*m.toNat
def spin (j h m : Bool) : Nat → Nat
  | 0 => pins j h m
  | t+1 => tick (2^6*idlePair (49+t)+spin j h m t)%2^6

def left (j h m : Bool) := if m then j else j ^^ h
def mid (h m e : Bool) := if m then !h else h ^^ e
def right (m e : Bool) := if m then e else !e
def result (j h e : Bool) := !(j ^^ (h && !e))

def Triple (y : Row) (i : Int) (j h m e : Bool) :=
  y (i-1)=left j h m ∧ y i=mid h m e ∧ y (i+1)=right m e

variable {x : Row} {j h m e a b c : Bool} {i r : Int} {s t : Nat}

theorem width (j h m : Bool) (t : Nat) : spin j h m t<2^6 := by
  cases t with
  | zero => exact (by decide : ∀j h m : Bool,pins j h m<2^6) j h m
  | succ t => rw [spin];exact Nat.mod_lt _ (by decide)

theorem advance (w : Strip x (r-6) 6 (spin j h m s))
    (p : ∀k,k<t → Strip (frame x k) r 2 (idlePair (49+s+k))) :
    Strip (frame x t) (r-6) 6 (spin j h m (s+t)) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact w
  | succ t ih =>
    have u := ih (fun k z => p k (by omega))
    have l := Pace.join u (p t (by omega)) (width _ _ _ _)
    rw [←Nat.add_assoc,spin,←Nat.add_assoc]
    exact l.next.trim (by decide) rfl

def triple (j h m e : Bool) := (left j h m).toNat+2*(mid h m e).toNat+4*(right m e).toNat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem final : ∀ j h m e z : Bool,
    let v := 2^(6+2)*z.toNat+(2^6*(if e then 3 else 0)+spin j h m 504)%2^(6+2)
    tick (tick (tick v))%2^3=triple j h m e := by decide +kernel

theorem fire (w : Strip (frame x t) (r-6) 6 (spin j h m 504))
    (q : Strip (frame x t) r 2 (if e then 3 else 0)) :
    Strip (frame x (t+3)) (r-6) 3 (triple j h m e) := by
  have u := Pace.join w q (width _ _ _ _)
  rcases u.branch with low|high
  · exact low.next.next.next.trim (by decide) (by
      simpa only [Bool.toNat_false,Nat.mul_zero,Nat.zero_add] using final j h m e false)
  exact high.next.next.next.trim (by decide) (by
    simpa only [Bool.toNat_true,Nat.mul_one,Nat.add_assoc] using final j h m e true)

theorem arrive (w : Strip x (r-6) 6 (spin j h m s))
    (p : Pulse x r (t+17*e.toNat) (49+s)) (z : s+t=495) :
    Triple (run x (t+12)) (r+↑t+7) j h m e := by
  have u := advance (t:=t+9) w (fun k l => p.1.1 k (by omega))
  rw [show s+(t+9)=504 by omega] at u
  have d : Strip (frame x (t+9)) r 2 (if e then 3 else 0) := by
    cases e with
    | false => exact p.1.2.1
    | true =>
      have v := p.1.1 (t+9) (by change t+9<t+17*1+9;omega)
      rw [show 49+s+(t+9)=553 by omega] at v
      exact v
  have f := fire u d
  have bit (k : Nat) (l : k<3) :
      run x (t+12) (r+↑t+7-1+↑k)=(triple j h m e).testBit k := by
    have g := f k l
    rw [frame,show r-6+↑k+↑(t+9+3:Nat)=r+↑t+7-1+↑k by omega] at g
    exact g
  have y := (by decide : ∀ j h m e : Bool,
      (triple j h m e).testBit 0=left j h m ∧
      (triple j h m e).testBit 1=mid h m e ∧
      (triple j h m e).testBit 2=right m e) j h m e
  have low := bit 0 (by decide)
  have center := bit 1 (by decide)
  have high := bit 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at low
  rw [Int.natCast_one,Int.sub_add_cancel] at center
  rw [show r+↑t+7-1+↑(2:Nat)=r+↑t+7+1 by omega] at high
  exact ⟨low.trans y.1,center.trans y.2.1,high.trans y.2.2⟩

theorem Triple.compute (u : Triple x i j h m e) : step x i=result j h e := by
  rw [step,u.1,u.2.1,u.2.2]
  exact (by decide : ∀j h m e : Bool,
    localRule (left j h m) (mid h m e) (right m e)=result j h e) _ _ _ _

theorem Triple.diagnostic (u : Triple x i j h m e) :
    step (Relay.put x i (!x i)) i≠step x i ↔ m≠e := by
  rw [step,step,Relay.put,Relay.put,Relay.put,if_neg (by omega),if_pos rfl,if_neg (by omega),
      u.1,u.2.1,u.2.2]
  exact (by decide : ∀j h m e : Bool,
    localRule (left j h m) (!mid h m e) (right m e)≠
      localRule (left j h m) (mid h m e) (right m e) ↔ m≠e) _ _ _ _

theorem ordinary (v : East x (-544) (packet a b c)) (w : Strip x (-550) 6 (pins j h m)) :
    Triple (run x 507) (-42) j h m ((a || b) && c) ∧
    run x 508 (-42)=result j h ((a || b) && c) := by
  have f := arrive (j:=j) (h:=h) (m:=m) (r:= -544) (s:=0) (t:=495)
    (e:=((a || b) && c)) w (third v) rfl
  rw [show (-544:Int)+↑(495:Nat)+7= -42 by decide] at f
  exact ⟨f,f.compute⟩

theorem override (v : East x (-544) (packet a b c)) (w : Strip x (-550) 6 (pins j h m))
    (d : Bool) :
    let y := Relay.put (run x 155) 0 d
    Triple (run y 352) (-42) j h m (d && c) ∧
    run y 353 (-42)=result j h (d && c) := by
  have b := advance (j:=j) (h:=h) (m:=m) (r:= -544) (s:=0) (t:=155) w
    (fun k l => (third v).1.1 k (by omega))
  have u : Strip (Relay.put (run x 155) 0 d) ((-389:Int)-6) 6 (spin j h m 155) := by
    intro k l
    rw [Relay.put,if_neg (by omega)]
    have z := b k l
    rw [frame,show (-544:Int)-6+↑k+↑(155:Nat)= -389-6+↑k by omega] at z
    exact z
  have f := arrive (s:=155) (t:=340) (e:=(d && c)) u (causal v d).2 rfl
  rw [show (-389:Int)+↑(340:Nat)+7= -42 by decide] at f
  exact ⟨f,f.compute⟩

end Rule30.Grid.Revisit.Meter.Receiver.Fork
