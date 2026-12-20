import Rule30.TrackSpoolSpindleAxleBackground

/-!
A common stationary detector, placed forty launch lengths west.
State 1 leaves all cells of the west clock unchanged through the
cutoff. State 2 produces the clock-forbidden suffix 0100. The
additional distance n lets the clock run for arbitrarily long first.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open HiddenTile (Strip)
open Watch.Four.Rail (Same)
open Quotient.Delay.Select (advance steps)
open Ruler (frame background)
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

def stepsTo (T n : Nat) := 123*(T/24)+5*n-1
def point (T n : Nat) : Int := 7-40*↑(T+n:Nat)
def cutoff (T n : Nat) := T+12*stepsTo T n+10
def clock := view background 7
def seat (x : Row) (T n : Nat) := view x (point T n)

def hit (x : Row) (t : Nat) :=
  run x t 0=false ∧ run x (t+1) 0=true ∧ run x (t+2) 0=false ∧ run x (t+3) 0=false

theorem moved (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (view x j) t i=run x t (j+i) := by
  have h := congrFun (focus x j t) (i-↑t)
  rwa [view,frame,frame,show i-↑t+↑t=i by omega,show j+(i-↑t)+↑t=j+i by omega] at h

theorem anchor (T n : Nat) : view background (point T n)=clock := by
  funext i
  rw [clock,view,view,point,Ruler.background,Ruler.background]
  congr 2
  omega

def Beats (T : Nat) := 24*(T/24)=T ∧ 0<T

variable {x : Row} {L T n t : Nat} {b : Bool}

theorem location (g : Beats T) (n : Nat) :
    point T n=↑T-8*↑(stepsTo T n)-1 := by
  unfold point stepsTo
  unfold Beats at g
  omega

theorem steady (g : Beats T) : frame background T=background := by
  rw [show T=12*(T/12) by unfold Beats at g;omega,Ruler.steady]

theorem untouched (h : Launch x 0 L true) (s : Nat) :
    Same (frame x (12*s)) background (-20*↑s+14) := by
  intro i l
  have u := Ruler.advance h.1 s
  by_cases w : i< -20*↑s
  · let k := (-20*↑s-1-i).toNat/20
    let z := (i%20).toNat
    have a := u.tape k z (by unfold z;omega)
    rw [show (0:Int)+↑(12*s:Nat)-20*↑s-20*(↑k+1)+↑z=i+↑(12*s:Nat)
      by unfold z k;omega] at a
    exact a.symm
  let z := (i+20*↑s).toNat
  have a := u.reg z (by unfold z;omega)
  rw [show (0:Int)+↑(12*s:Nat)-20*↑s+↑z=i+↑(12*s:Nat) by unfold z;omega] at a
  rw [frame,←a,Ruler.background,show (i%20).toNat=z by unfold z;omega]
  exact (by decide : ∀v : Fin 14,(Packet.trit.state (Ruler.pulse true)).testBit v.val=
    (Weighted.code Weighted.pad).testBit v.val) ⟨z,by unfold z;omega⟩

theorem early (g : Beats T) (u : Same x background (-↑(22*T:Nat))) (n : Nat)
    (i : Int) (l : i≤0) (d : t≤T) :
    run (seat x T n) t i=run clock t i := by
  rw [seat,←anchor T n,moved,moved]
  apply light_cone
  intro j _ hi
  exact u j (by unfold point at hi;have := g.2;omega)

theorem rhythm (g : Beats T) (u : Same x background (-↑(22*T:Nat)))
    (h : Launch (frame x T) 0 L true) (n : Nat) (i : Int) (l : i≤0) (d : t≤cutoff T n) :
    run (seat x T n) t i=run clock t i := by
  by_cases f : t≤T
  · exact early g u n i l f
  let s := (t-T)/12
  let r := (t-T)%12
  let k := T+12*s
  have eq : t=k+r := by unfold k s r;omega
  rw [seat,←anchor T n,moved,moved,eq,run_add,run_add background]
  apply light_cone
  intro j _ a
  have v : Same (frame x k) background (-20*↑s+14) := by
    rw [show k=T+12*s by rfl,Ruler.add]
    exact untouched h s
  have w : frame background k=background := by
    rw [show k=T+12*s by rfl,Ruler.add,steady g,Ruler.steady]
  have z := (v (j-↑k) (by
    rw [location g n] at a
    unfold cutoff at d
    unfold k
    unfold s
    unfold r at a
    omega)).trans (congrFun w (j-↑k)).symm
  rwa [frame,frame,show j-↑k+↑k=j by omega] at z

end Rule30.TrackSpool.Spindle.Axle.Station
