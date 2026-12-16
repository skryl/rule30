import Rule30.TrackFrontTowerOrigin

namespace Rule30.TrackFront.Tower
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low)
open TrackHeartbeat (Beat Settles)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 420000

variable {x : Row} {i j a : Int} {p q s t T : Nat}

def Complete (x : Row) := ∀i,∃p,Closed x i p

theorem around (h : Complete x) (i : Int) (l : 0<p) (T : Nat) :
    ∃s,T≤s ∧ p∣s ∧ ∀j,j≤i → origin x j=run x s j := by
  obtain ⟨q,u,t,b⟩ := h i
  obtain ⟨s,g,d,v⟩ := common l u (max T t)
  exact ⟨s,by omega,d,fun j e => freeze (b j e) u (by omega) v⟩

theorem locked (h : Complete x) (b : Beat x i p T) (u : 0<p) :
    Beat (origin x) i p 0 := by
  intro t _
  obtain ⟨s,l,d,v⟩ := around h (i+↑(t+p:Nat)) u T
  rw [light_cone (x:=origin x) (y:=run x s) (t:=t+p) (fun j _ m => v j m),
    light_cone (x:=origin x) (y:=run x s) (t:=t) (fun j _ m => v j (by omega)),
    ←run_add,←run_add,←Nat.add_assoc,b _ (by omega)]

theorem keeps (h : Complete x) (b : Quiet x a) : Quiet (origin x) a := by
  obtain ⟨s,_,⟨k,rfl⟩,w⟩ := around h (a+6) (p:=11) (by decide) 0
  refine ⟨Coupler.Wicket.Compact.transfer (n:=7) (fun j l => (w j (by omega)).symm)
    (by decide) (Coupler.Wicket.before b.1 (fun i _ => b.2 i)),?_⟩
  intro j l
  obtain ⟨r,_,⟨m,rfl⟩,f⟩ := around h (a+3+↑(11*j:Nat)) (p:=11) (by decide) 0
  apply b.2 (m+j)
  rw [Low,Nat.mul_add,run_add,light_cone (y:=origin x) (fun i _ g => (f i g).symm)]
  exact l

end Rule30.TrackFront.Tower
