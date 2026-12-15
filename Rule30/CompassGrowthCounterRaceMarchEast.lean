import Rule30.CompassGrowthCounterRaceMarchWest

/-!
The outbound leg uses no walker measurements. Both debits
in each pair use a raw site. The actual Rule 30 write on
the eastbound ray is the second debit bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
open Beacon (Marker)

variable {q i : Nat} {z : Row}

theorem eastern (a : z (pin q i)=true) :
    Follows .east (east q (286*i)) z .half (east q (286*i+1)) 1 :=
  ⟨.none,.east,by simp [issue,route,raw,eastSite,a],by rw [unchanged,rightward]⟩

theorem easternEnd (a : Marker z 0) (q : Nat) :
    Follows .east (east q (286*q)) z (.west false) (west false q 0) 9 := by
  refine ⟨.none,.hold,?_,by rw [unchanged,home]⟩
  simp [issue,route,raw,eastSite,show pin q q=8 by unfold pin;omega,(endpoints a).1]

theorem paired (a : Marker z 0) (l : i<q) :
    Follows .half (east q (286*i+1)) (step z) .ex (east q (286*i+2)) 1 :=
  ⟨.none,.east,by simp [issue,route,raw,eastNext,paidAgain a l],by rw [unchanged,rightward]⟩

theorem easternOne (q i : Nat) (z : Row) :
    Follows .ex (east q (286*i+2)) z .ex2 (east q (286*i+3)) 1 :=
  ⟨.none,.east,rfl,by rw [unchanged,rightward]⟩

theorem easternTwo (q i : Nat) (z : Row) :
    Follows .ex2 (east q (286*i+3)) z .east (east q (286*(i+1))) 283 :=
  ⟨.none,.east,rfl,by rw [unchanged,rightward,show 286*i+3+283=286*(i+1) by omega]⟩

theorem advanceEast (a : Ready z 0) (h : 0<q) (l : i≤q) :
    Advances (eastAt q i) (east q (286*i)) (run z (286*i)) := by
  unfold Advances
  by_cases e : i=q
  · subst i
    rw [again]
    refine ⟨9,_,easternEnd (a.east q) _,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
    rw [←run_add]
    have g : Ready (run z (286*q+9)) 2 := a.shift (by omega)
    exact At.west (i:=0) g h (Nat.zero_le _)
  have b : i<q := by omega
  rw [takeOne b]
  refine ⟨1,_,eastern (pairs (a.east i) b).1,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
  rw [←run_add];exact .half a h b

theorem advanceHalf (a : Ready z 0) (h : 0<q) (l : i<q) :
    Advances (half q i) (east q (286*i+1)) (run z (286*i+1)) := by
  rw [Advances,takeTwo l]
  refine ⟨1,_,paired (a.east i) l,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
  rw [←run_add];exact .ex a h l

theorem advanceEx (a : Ready z 0) (h : 0<q) (l : i<q) :
    Advances (ex q i) (east q (286*i+2)) (run z (286*i+2)) := by
  rw [Advances,grantX]
  refine ⟨1,_,easternOne _ _ _,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
  rw [←run_add];exact .ex2 a h l

theorem advanceEx2 (a : Ready z 0) (h : 0<q) (l : i<q) :
    Advances (ex2 q i) (east q (286*i+3)) (run z (286*i+3)) := by
  rw [Advances,grantX2]
  refine ⟨283,_,easternTwo _ _ _,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
  rw [←run_add,show 286*i+3+283=286*(i+1) by omega]
  exact .east a h (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
