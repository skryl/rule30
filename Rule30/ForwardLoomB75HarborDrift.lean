import Rule30.ForwardLoomB75HarborRelay

namespace Rule30.ForwardLoom.B75.Harbor
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
open Rule30.TrackChime hiding span
open Rule30.TrackChime.Trio (State)
open Rule30.HiddenTile.Ivy.Bud (Stored)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! During every ordinary (unpadded) flight except the last, two
consecutive flight starts expose the same control shifted one cell.
For the first 1,111 ticks the light cone of x=−885 fits inside it.
Three highs on x=−884 would then violate Rule 30. -/

def burst (x : Row) (t : Nat) :=
  run x t sensor=true ∧ run x (t+64360) sensor=true ∧ run x (t+64361) sensor=true

def sweep (x : Row) (t : Nat) := ∀i : Nat,i<58 → burst x (t+8+1111*i)

variable {x y : Row} {k t j u : Nat}

theorem aboard (g : Sent x y 0 k) (j : Nat) (l : j≤k+1) :
    Courier.Port (view (run x (64360*j)) (242+↑(k+1-j:Nat)))
      (Courier.prepare 0 (k+1-j) y) (payload x k) := by
  have h : Courier.Port (source x k)
      (Courier.prepare 0 j (Courier.prepare 0 (k+1-j) y)) (payload x k) := by
    rw [←Courier.Sink.concat,Nat.add_sub_of_le l]
    exact g
  have r := Courier.ship h
  have e : Courier.trip 0 (source x k) j=view (run x (64360*j)) (242+↑(k+1-j:Nat)) := by
    funext a
    rw [Courier.trip,source,Fir.view_run,view,view,view,show Courier.period 0=64360 by rfl]
    congr 1;omega
  rwa [e] at r

theorem drift (g : Sent x y 0 k) (l : j<k) (i : Int) (a : -1995≤i) (b : i≤225) :
    run x (64360*(j+1)) i=run x (64360*j) (i+1) := by
  let r := i-(242+↑(k+1-(j+1):Nat))
  have e : r<0 := by unfold r;omega
  have p := (aboard g (j+1) (by omega)).1 r e
  have q := (aboard g j (by omega)).1 r e
  rw [view,show (242+↑(k+1-(j+1):Nat):Int)+r=i by unfold r;omega] at p
  rw [view,show (242+↑(k+1-j:Nat):Int)+r=i+1 by unfold r;omega] at q
  rw [p,q]
  have f : (↑(k+1-(j+1):Nat):Int)=↑k-↑j := by rw [Int.ofNat_sub (by omega : j+1≤k+1)];omega
  have w : (↑(k+1-j:Nat):Int)=↑k-↑j+1 := by rw [Int.ofNat_sub (by omega : j≤k+1)];omega
  apply Courier.stable _ _ _ _ e <;> rw [show Courier.period 0=64360 by rfl] <;>
    unfold r <;> simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] <;> omega

theorem cone (g : Sent x y 0 k) (l : j<k) (h : u<1111) :
    run x (64360*(j+1)+u) (sensor-1)=run x (64360*j+u) sensor := by
  rw [run_add,run_add]
  have e : run (run x (64360*j)) u sensor=
      run (view (run x (64360*j)) 1) u (sensor-1) := by
    rw [Fir.view_run,view,show 1+(sensor-1)=sensor by omega]
  rw [e]
  apply light_cone
  intro i a b
  rw [view,Int.add_comm]
  exact drift g l i (by unfold sensor at *;omega) (by unfold sensor at *;omega)

theorem impossible (g : Sent x y 0 k) (l : j<k) (h : u<1111) :
    ¬burst x (64360*j+u) := by
  rintro ⟨a,b,c⟩
  rw [show 64360*j+u+64361=64360*(j+1)+u+1 by omega,run,step,cone g l h,a,
    show 64360*(j+1)+u=64360*j+u+64360 by omega,b,localRule] at c
  exact Bool.false_ne_true c

/-- Every phase of a flight overlaps one of the 58 tests. -/
theorem cover (t : Nat) : ∃i j u : Nat,i<58 ∧ u<1111 ∧
    t+8+1111*i=64360*j+u ∧ 64360*j≤t+8+64360 := by
  let d := (t+8)%64360
  by_cases l : d<1111
  · refine ⟨0,(t+8)/64360,d,by decide,l,?_⟩
    unfold d
    omega
  let i := (64360-d+1110)/1111
  refine ⟨i,(t+8)/64360+1,d+1111*i-64360,?_⟩
  unfold i d at *
  omega

theorem close (g : Sent x y 0 k) (s : sweep x t) : time 0 k+655≤t+129383 := by
  obtain ⟨i,j,u,a,b,e,h⟩ := cover t
  have v := s i a
  rw [e] at v
  have f : k≤j := Nat.le_of_not_lt (fun q => impossible g q b v)
  rw [time,show Courier.period 0=64360 by rfl]
  omega

end Rule30.ForwardLoom.B75.Harbor
