import Rule30.TrackFlagCruisePulse

/-! At every needed event the new stencil distinguishes the true
motion from each other permitted displacement. The shallow cases
use a fixed 01111 word and the deep cases use prior blank cells. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

def picked (p : CTS.Program) (x : Row) (u : Nat) := (message p x (P p*u)).isSome

variable {p : CTS.Program} {e d u i : Nat} {w z : Word} {b : Bool}

theorem subset (h : picked p ((Queue.code p).row w) u=true) :
    signal p ((Queue.code p).row w) u=true := by
  rw [picked,Option.isSome_iff_exists] at h
  obtain ⟨r,h⟩ := h
  obtain ⟨a,m,v⟩ := event h
  have f := (arrival h).1
  rw [location v] at f
  rw [signal,position,strobe v,show (panel p).P=P p by rfl,
    show (panel p).source-↑m+↑(P p*u:Nat)=(panel p).source+↑(P p*u:Nat)-↑m by omega]
  exact f

theorem distinct (v : Event p e (P p*u) d)
    (g : signal p ((Queue.code p).row w) u=true)
    (a : Nat) (l : a≤4)
    (diff : ∀z : Int,1≤z → z≤2 →
      let t := P p*u
      let x := (Queue.code p).row w
      run x t (path p t+↑a)≠run x t (path p t+↑a+z)) :
    picked p ((Queue.code p).row w) u=true := by
  apply emits v
  · rw [signal,position,strobe v] at g
    rw [location v,show (panel p).source+↑(P p*u:Nat)-↑d=(panel p).source-↑d+↑(P p*u:Nat) by omega]
    exact g
  intro j y z k
  by_cases e : 1≤j
  · refine ⟨a,by omega,by omega,?_⟩
    rw [view,view,←Int.add_assoc]
    exact diff j e z
  refine ⟨↑a-j,by omega,by omega,?_⟩
  rw [view,view,Int.sub_add_cancel,show path p (P p*u)+(↑a-j)=path p (P p*u)+↑a+(-j) by omega]
  exact Ne.symm (diff (-j) (by omega) (by omega))

theorem shallow (h : Starts p) (v : Event p e (P p*u) d) (l : d≤2)
    (g : signal p ((Queue.code p).row w) u=true) :
    picked p ((Queue.code p).row w) u=true := by
  apply distinct v g (d+2) (by omega)
  intro j y z
  dsimp only
  have a := Raw.stripe h w u j y (by omega)
  unfold Queue.Panel.after Ruler.frame at a
  have loc := location v
  have r : (panel p).source=(-2:Int) := rfl
  rw [show path p (P p*u)+↑(d+2:Nat)=0+↑(P p*u:Nat) by omega,
    show (0:Int)+↑(P p*u:Nat)+j=j+↑(P p*u:Nat) by omega]
  exact a

theorem deep (l : live p z i) (f : 2≤i)
    (h : signal p ((Queue.code p).row w) (day p z i b)=true)
    (zro : ∀j,j<i → value p ((Queue.code p).row w) z j b=false) :
    picked p ((Queue.code p).row w) (day p z i b)=true := by
  have v := Event.photo z i b l
  apply distinct v h 0 (by decide)
  intro j y a
  dsimp only
  let k := (↑i-j).toNat
  have r : k<i := by unfold k;omega
  have low := (earlier (p:=p) (w:=w) (z:=z) r b).trans (zro k r)
  rw [signal,position,strobe v] at h
  let t := P p*day p z i b
  have e : path p t=(panel p).source+↑t-↑(i+1:Nat) := location v
  have q : run ((Queue.code p).row w) t (path p t)=true := by
    rw [e,show (panel p).source+↑t-↑(i+1:Nat)=(panel p).source-↑(i+1:Nat)+↑t by omega]
    exact h
  simp only [Int.natCast_zero,Int.add_zero]
  change run _ t (path p t)≠run _ t (path p t+j)
  rw [q,show path p t+j=offset (panel p) k+↑t by unfold k offset;omega]
  exact fun d => Bool.false_ne_true (low.symm.trans d.symm)

end Rule30.TrackFlag.Glide.Cruise
