import Rule30.CompassQueueFlareRunwayLiveSimulation

/-! Four independent suppressions. The marked parses disappear
at the original dates even when all addresses are admitted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
open Duet (Site located)
open Fast (Clock)
open Ruler (frame)

set_option maxRecDepth 5000 in
theorem singletonSites :
    let c := clock (.single true)
    Site c 0 0 0 74 ∧ Site c 305 3 610 676 := by
  let c := clock (.single true)
  have e : c.tap 4=66 := c.locate ((upper _).higher 24) 4 (by
    rw [show c.P=2 from rfl];decide +kernel)
  have a : c.E+305=launch 3 [true,false] := rfl
  refine ⟨located (q:=c) (n:=0) (j:=0) (w:=[]) rfl rfl ?_,
    located (q:=c) (n:=305) (j:=3) (w:=[false]) a rfl ?_⟩
  · rw [show c.tap (0+1)=74 from firstTap _]
    rfl
  rw [show 3+1=4 from rfl,e]
  rfl

theorem directSites :
    Site (clock (.pair false true)) 3 3 6 69 ∧
    Site (clock (.pair true true)) 2433 3 4866 4932 := by
  have a : (clock (.pair false true)).E+3=launch 3 [true] := rfl
  have b : (clock (.pair true true)).E+2433=launch 3 [true,true,false] := rfl
  refine ⟨located a rfl ?_,located b rfl ?_⟩ <;> rw [show 3+1=4 from rfl,pairTap] <;> rfl

def attempt (s : Tape) (d j t : Nat) :=
  fun i : Int => Duet.edit (start s) d ↑j t (i+↑t)

theorem drift (s : Tape) {d j t : Nat} {i : Int} (h : d≤t) (p : ↑j=i+↑d) :
    Rightmost (attempt s d j t) (frame (start s) t) i := by
  have q : Rightmost (Copy.flip (run (start s) d) ↑j) (run (start s) d) ↑j := by
    constructor
    · rw [Copy.flip,if_pos rfl];simp
    intro k l
    rw [Copy.flip,if_neg (by omega)]
  have f := q.after (t-d)
  rw [←run_add,Nat.add_sub_of_le h,show (↑j:Int)+↑(t-d:Nat)=i+↑t by omega] at f
  constructor
  · rw [attempt,Duet.edit,if_neg (by omega)]
    exact f.1
  intro k l
  rw [attempt,Duet.edit,if_neg (by omega)]
  exact f.2 _ (by omega)

def Reject (s : Tape) (t d j : Nat) :=
  ¬(clock s).Mark 2 1 (attempt s d j t) ∧ Veto s d j

theorem present {s : Tape} {n k d j : Nat} (p : Site (clock s) n k d ↑j)
    (h : Veto s d j) : Reject s d d j := by
  refine ⟨?_,h⟩
  rintro ⟨l,w,_,g⟩
  have e : attempt s d j d=
      fun i => Copy.flip (run (start s) d) ↑j (i+↑d) := by
    funext i
    rw [attempt,Duet.edit,if_neg (by omega),Nat.sub_self,run]
  rw [e] at g
  exact p.2.2.2 l w g

theorem previous {s : Tape} {d j t n k b : Nat}
    (p : ↑j=(clock s).tap k+↑d) (u : d≤t) (e : t=(clock s).P*n)
    (g : (clock s).E+n=launch b [true,false]) (a : k<b)
    (f : k/3%2≠1) (h : Veto s d j) : Reject s t d j := by
  refine ⟨?_,h⟩
  rintro ⟨l,w,v,c⟩
  have r : Rightmost (attempt s d j t) ((clock s).row n) ((clock s).tap k) := by
    rw [Clock.row,←e]
    exact drift s u p
  have z := onlyAddress c r g a
  exact f (by rw [←z];exact v)

theorem singleReject :
    Reject (.single true) 610 0 74 ∧ Reject (.single true) 610 610 676 := by
  refine ⟨previous (n:=305) (k:=1) (b:=3) ?_ (by decide) rfl rfl
    (by decide) (by decide) singletonVeto.1,present singletonSites.2 singletonVeto.2⟩
  rw [firstTap];rfl

theorem directReject :
    Reject (.pair false true) 6 6 69 ∧ Reject (.pair true true) 4866 4866 4932 :=
  ⟨present directSites.1 directVeto.1,present directSites.2 directVeto.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
