import Rule30.CompassQueueFlareRunwayDamage

/-! Every one of the nine one-cell vetoes prevents the actual
marked parse at the successful branch's command time, as well
as preventing every stationary report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Duet (Site)
open Fast (Clock)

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
    (g : (clock s).E+n=launch b [true]) (a : k<b)
    (f : k/3%2≠1) (h : Veto s d j) : Reject s t d j := by
  refine ⟨?_,h⟩
  rintro ⟨l,w,v,c⟩
  have r : Rightmost (attempt s d j t) ((clock s).row n) ((clock s).tap k) := by
    rw [Clock.row,←e]
    exact drift s u p
  have z := onlyAddress c r g a
  exact f (by rw [←z];exact v)

theorem singleReject :
    Reject (.single true) 98 0 74 ∧ Reject (.single true) 98 98 164 := by
  refine ⟨previous (n:=49) (k:=1) (b:=3) ?_ (by decide) rfl rfl
    (by decide) (by decide) singletonVeto.1,present singletonSites.2 singletonVeto.2⟩
  rw [firstTap];rfl

theorem directReject :
    Reject (.pair false true) 6 6 69 ∧ Reject (.pair true true) 770 770 836 :=
  ⟨present directSites.1 directVeto.1,present directSites.2 directVeto.2⟩

theorem missReject : Reject branch 7090 770 836 := by
  refine ⟨?_,descentVeto.2.1⟩
  rintro ⟨l,w,_,p⟩
  have r : Rightmost (attempt branch 770 836 7090) (q.row 3545) (q.tap 4) :=
    drift branch (d:=770) (j:=836) (t:=7090) (by decide) (by rw [taps.2.1];rfl)
  have e : q.E+3545=launch 9 [true] := rfl
  have a := onlyAddress p r e (by decide)
  subst l
  exact notFour w p

theorem descentReject :
    Reject branch 7090 0 74 ∧ Reject branch 7090 770 836 ∧
    Reject branch 7090 770 830 ∧ Reject branch 7090 818 878 ∧
    Reject branch 7090 7090 7140 := by
  obtain ⟨g,_,h,j,l⟩ := descentVeto
  refine ⟨previous (n:=3545) (k:=1) (b:=9) ?_ (by decide) rfl rfl (by decide) (by decide) g,
    missReject,previous (n:=3545) (k:=7) (b:=9) ?_ (by decide) rfl rfl
      (by decide) (by decide) h,
    previous (n:=3545) (k:=7) (b:=9) ?_ (by decide) rfl rfl
      (by decide) (by decide) j,
    present descentSites.2.2 l⟩
  · rw [firstTap];rfl
  · change (↑(830:Nat):Int)=q.tap 7+↑(770:Nat)
    rw [taps.2.2];rfl
  change (↑(878:Nat):Int)=q.tap 7+↑(818:Nat)
  rw [taps.2.2];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
