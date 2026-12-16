import Rule30.TagRelayApexBridgeFault

/-! After the 96-tick disturbance the sensor agrees with the healthy trajectory for the rest of any Bridge command. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Ruler (frame)
open Rule30.Packet (Has)
open Sixteen.Switch (Table Program)
namespace Bridge.Fault
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble}

theorem rail {r : Receiver} (g : Ready x (route r n y) 5) (b : 148≤n)
    (l : 96≤t) (u : t≤96+11*n) :
    run (Loss.erase x) t sensor=run x (2066+t) sensor := by
  have a : plan.rail n= -1736-9*(n:Int) := rfl
  have d : plan.date n=1500+10*n := rfl
  by_cases c : t≤95+9*n
  · have q := Loss.observe g b (t:=2066+t) (by omega)
    rw [Loss.trial,if_neg (by omega),Nat.add_sub_cancel_left,
      Loss.missed,if_neg (by omega)] at q
    rw [q,Beacon.hears g b (by omega),Fixed.tone,if_neg (by omega)]
  have p := routed g b
  have low (s : Nat) (j : Int) (w : s≤Loss.flight n)
      (v : j-759-↑s<plan.rail n) :
      run (Loss.erase x) s j=run x (2066+s) j := by
    have z := Loss.lower p w v
    rw [Loss.coordinates,frame,frame,start,Fir.view_run,Fir.view_run,view,view,
        ←run_add,show 662+(1404+s)=2066+s by omega,
        show (759:Int)+(j-759-↑s+↑s)=j by omega,
        show (-645:Int)+(j-759-↑s+↑(1404+s:Nat))=j by omega] at z
    exact z
  by_cases h : t≤Loss.flight n
  · exact low _ _ h (by unfold sensor;omega)
  have e : Loss.flight n=96+10*n := rfl
  let m := t-Loss.flight n
  rw [show t=Loss.flight n+m by unfold m;omega,←Nat.add_assoc,run_add,
      run_add x (2066+Loss.flight n) m]
  apply light_cone
  intro j _ v
  exact low _ _ (Nat.le_refl _) (by unfold m sensor at *;omega)

theorem landing (g : Ready x (Cross.issue n y) 5) (b : 1249≤n)
    (l : 96≤t) (u : t≤1515+10*n) :
    run (Loss.erase x) t sensor=run x (2066+t) sensor := by
  by_cases h : t≤1345+10*n
  · exact rail (r:=Cross.reader) (n:=n) (y:=Cross.supply y) g (by omega) l (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
  rw [←Nat.add_assoc,show 2066+(1345+10*n)=3411+10*n by omega,
      run_add,run_add x (3411+10*n) s]
  apply light_cone
  intro j _ v
  unfold sensor at v
  have z := ((received g (by omega)).1 (j-(↑n-1150)) (by omega)).trans
    ((Cross.message_at g (by omega)).1 (j-(↑n-1150)) (by omega)).symm
  rwa [view,view,show (n:Int)-1150+(j-(↑n-1150))=j by omega] at z

theorem stable (p : Program) (g : Ready x (drive p y) 5)
    (l : 96≤t) (u : 2066+t≤date p) :
    run (Loss.erase x) t sensor=run x (2066+t) sensor := by
  rw [drive] at g
  have b : 1249≤gap p := by unfold gap;omega
  by_cases h : t≤1515+10*gap p
  · exact landing g b l h
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
  have q := moving p (arrived g (by omega)) (Cross.arrived g (by omega))
    (t:=s) (j:=sensor-(↑(gap p)-1229))
    (by unfold gap date at *;omega) (by unfold sensor gap;omega)
  rw [Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show (↑(gap p):Int)-1229+(sensor-(↑(gap p)-1229))=sensor by omega] at q
  rw [←Nat.add_assoc,show 2066+(1515+10*gap p)=3581+10*gap p by omega]
  exact q

end Bridge.Fault


end Rule30.TagRelay.Apex
