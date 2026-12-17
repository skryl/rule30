import Rule30.TrackLyricWestProbeSyncCM

/-! Two equal-length fresh words demand opposite terminal decisions.
The old countdown and every earlier sample have been cleared. Both
entire capture intervals lie strictly after both original openings. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
open Stretch (high rawData)
open Rapid.Code (tape)
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 1700

def active (p : CTS.Program) (w : Word) (k t : Nat) (z : List Pair) :=
  let T := date p w k t
  opening p w k t ∧ beginTime p w.length≤T ∧
  station p (trace p w) w.length T=some (0,z) ∧
  z.length=interval p w.length k ∧ z=rawData (trace p w) (T-z.length) z.length

def contrast (p : CTS.Program) (w v : Word) :=
  w.length=v.length ∧ ∃k t r x y,
    active p w k t x ∧ active p v k r y ∧ x.length=y.length ∧
    max t r<date p w k t-x.length ∧ max t r<date p v k r-y.length ∧
    line p w k=[] ∧ line p v k≠[] ∧
    positiveBit (high x)=true ∧ positiveBit (high y)=false

variable {p : CTS.Program} {P v w : Word} {k t r : Nat}

theorem recorded (o : opening p w k t) (a : arrives p w k t) :
    active p w k t (observed p w k t) := by
  refine ⟨o,a.2.2.1,a.2.2.2,length ..,?_⟩
  rw [length]
  rfl

theorem late (o : opening p w k t) (a : 0<k) (c : opening p v k r) (l : w.length=v.length) :
    max t r<date p w k t-(observed p w k t).length := by
  have y := early o a
  have g := early c a
  rw [←l] at g
  rw [span] at y g
  have z := Nat.two_pow_pos (depth p w.length k)
  rw [length,date,interval,span]
  omega

theorem distinction (P w v : Word) (c : ∃u,w=true::u) (d : ∃u,v=true::u)
    (l : w.length=v.length) (a : accepts (table P) ((Queue.code (table P)).row w))
    (b : ¬accepts (table P) ((Queue.code (table P)).row v)) : contrast (table P) w v := by
  have neg := mt (universal P v d).mpr b
  obtain ⟨w,rfl⟩ := c
  obtain ⟨v,rfl⟩ := d
  obtain ⟨_,e⟩ := a
  obtain ⟨k,t,o,g,_⟩ := actualOpening (P:=P) (v:=w) e
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::w≠[];simp) g
  have y : line (table P) (true::v) k≠[] := fun z => neg ⟨k,z⟩
  obtain ⟨r,h⟩ := Contact.opens (p:=table P) (w:=true::v) (n:=k) y
  have q := every o i
  have u := every h i
  refine ⟨l,k,t,r,_,_,recorded o q,recorded h u,?_,late o i h l,?_,g,y,
    (measurement o i q.2.1).2.2.mpr g,?_⟩
  · rw [length,length,l]
  · rw [Nat.max_comm];exact late h i o l.symm
  exact Bool.eq_false_iff.mpr (mt (measurement h i u.2.1).2.2.mp y)

theorem opposite (Y : Nat) :
    let b := Two.CM.example3
    ∃j,Y≤j ∧ j≤Y+1 ∧ contrast Fixed.source (tape b 1 j) (tape b 0 (j+1)) ∧
      accepts Fixed.source (Fixed.encoding.row (tape b 1 j)) ∧
      ¬accepts Fixed.source (Fixed.encoding.row (tape b 0 (j+1))) := by
  let b := Two.CM.example3
  obtain ⟨j,l,u,h⟩ := Roll.matched b Y
  have a : accepts Fixed.source (Fixed.encoding.row (tape b 1 j)) :=
    (fixed _ _).mpr ((Two.CM.example3_result 1 j).mpr (by decide))
  have d : ¬accepts Fixed.source (Fixed.encoding.row (tape b 0 (j+1))) :=
    fun e => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 (j+1)).mp ((fixed _ _).mp e))
  obtain ⟨s,e⟩ := Roll.starts b 1 j
  obtain ⟨z,f⟩ := Roll.starts b 0 (j+1)
  have c : ∃u,tape b 1 j=true::u :=
    ⟨[false,false,false,false,false,false,false]++Weave.input s,e⟩
  have r : ∃u,tape b 0 (j+1)=true::u :=
    ⟨[false,false,false,false,false,false,false]++Weave.input z,f⟩
  exact ⟨j,l,u,distinction Fixed.P _ _ c r h.1 a d,a,d⟩

theorem necessary (Y : Nat) (choose : Nat → Nat → Nat → Bool) :
    let b := Two.CM.example3
    ∃x y,x≤1 ∧ Y≤y ∧ y≤Y+2 ∧ ∃k t z,active Fixed.source (tape b x y) k t z ∧
      choose (tape b x y).length k z.length≠positiveBit (high z) := by
  let b := Two.CM.example3
  obtain ⟨j,l,u,⟨g,k,t,r,x,y,a,c,h,_,_,_,_,m,n⟩,_,_⟩ := opposite Y
  by_cases d : choose (tape b 1 j).length k x.length=true
  · rw [g,h] at d
    exact ⟨0,j+1,by decide,by omega,by omega,_,_,_,c,by rw [d,n];decide⟩
  exact ⟨1,j,by decide,l,by omega,_,_,_,a,by rw [m];exact d⟩

end Rule30.TrackLyric.West.Probe.Sync
