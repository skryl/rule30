import Rule30.ForwardLoomParcelWait

/-! The last cell of the later 0001 is exactly the bit at the
original write, after any number of complete waiting pairs. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

def head (X : Row) (q : Bool) :=
  run X 22 4=q ∧
  output (run X 26)=(if q then [true,true] else loop) ∧
  (q=true → returned (run X 14)=loop ∧ east (run X 22)=loop ∧
    Strike X 13 ∧ Harvest.Intervention X) ∧
  (q=false → Harvest.Returns X 54)

theorem read {q : Bool} {x : Nat} (g : low (home (!q)) x) :
    head (Harvest.lane Harvest.terminal x) q := by
  cases q
  · obtain ⟨a,_,m⟩ := Harvest.unmarked g
    obtain ⟨s,k,t⟩ := Harvest.start (p:=true) g
    obtain ⟨y,l,e⟩ := Harvest.send k Harvest.passcold
    refine ⟨?_,m,by simp,fun _ => a⟩
    rw [show 22=2*(7+4) by decide,(t.join e).eq]
    have r := exposed l (Recall.pre Harvest.later Live.supply)
      [false,true,false,false] (by decide +kernel)
    simp only [east,List.cons.injEq,and_true] at r
    exact r.2.2.2
  obtain ⟨a,d,s⟩ := Harvest.marked g
  have m := d
  simp only [east,loop,List.cons.injEq,and_true] at m
  refine ⟨m.2.2.2,?_,fun _ => ⟨a,d,s,Harvest.veto g⟩,by simp⟩
  have e := (Watched.alarm_iff _).mp s.packet.1.1
  rw [output,show 26=2*13 from rfl,e.1,e.2]
  exact s.packet.2

theorem readBack (b flip : Bool) (k : Nat) :
    let X := trial b flip k
    let Y := run X (86+108*k)
    X 3=(b ^^ flip) ∧ run Y 22 4=X 3 ∧ head Y (b ^^ flip) := by
  have f : (trial b flip k) 3=(b ^^ flip) := by
    have u : returned (trial b flip k)=packet (b ^^ flip) := by
      cases flip
      · rw [←atWrite,Bool.xor_false,actual]
      rw [←editWrite,Bool.xor_true,revised]
    simp only [returned,packet,List.cons.injEq,and_true] at u
    exact u.2.2.2
  obtain ⟨x,g,r⟩ := parked b flip k
  dsimp only
  rw [show 86+108*k=2*(43+54*k) by omega,r.eq,f]
  exact ⟨rfl,(read g).1,read g⟩

theorem signal (k : Nat) :
    let X := Parcel.input true (Parcel.tape k)
    let Y := run X (time k)
    returned (run X 76)=loop ∧
    returned (run Y 14)=returned (run X 76) ∧
    east (run Y 22)=returned (run X 76) ∧
    flag (run Y 26)=[true,true] ∧
    Strike X (94+54*k) ∧ Harvest.Intervention Y := by
  obtain ⟨x,g,e⟩ := ordinaryEnd true k
  obtain ⟨a,d,l⟩ := Harvest.marked g
  dsimp only
  rw [show time k=2*(81+54*k) by unfold time;omega,e.eq,
    actual,show 94+54*k=(81+54*k)+13 by omega]
  exact ⟨rfl,a,d,l.packet.2,e.strike l,Harvest.veto g⟩

theorem silent (k : Nat) :
    let X := Parcel.input false (Parcel.tape k)
    let Y := run X (time k)
    returned (run X 76)=Harvest.zeroes ∧
    returned (run Y 26)=loop ∧ Harvest.Returns Y 54 ∧ Cycle.Safe X := by
  obtain ⟨x,g,e⟩ := ordinaryEnd false k
  obtain ⟨a,d,_⟩ := Harvest.unmarked g
  dsimp only
  rw [show time k=2*(81+54*k) by unfold time;omega,e.eq,actual]
  exact ⟨rfl,d,a,e.safe a.intact⟩

theorem diagnostics (k : Nat) :
    let w := Parcel.tape k
    let X := Parcel.edited true w
    let Y := Parcel.edited false w
    Harvest.Returns (run X (86+108*k)) 54 ∧ Cycle.Safe X ∧
    Strike Y (56+54*k) ∧
    firstGap (Parcel.input true w) (time k+26) ∧ ¬doubleLow (Parcel.input false w) := by
  obtain ⟨x,h,f⟩ := parked true true k
  obtain ⟨y,g,e⟩ := parked false true k
  have l := (Harvest.unmarked h).1
  have a := (signal k).2.2.2.2.1
  dsimp only
  rw [editWrite,editWrite,show 86+108*k=2*(43+54*k) by omega,f.eq,
    show 56+54*k=(43+54*k)+13 by omega,show time k+26=2*(94+54*k) by unfold time;omega]
  exact ⟨l,f.safe l.intact,e.strike (Harvest.marked g).2.2,a.first,(silent k).2.2.2.intact⟩

end Rule30.ForwardLoom.Parcel
