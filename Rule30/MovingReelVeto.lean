import Rule30.MovingReelProbe

/-! Reverse the one transmitted cell at any hop. The *entire*
sensor column is then identical to a normal trajectory carrying
the opposite answer, even before and after the launch windows. -/
namespace Rule30.MovingReel
open ForwardLoom.Braid (view)
open HiddenTile.Holly.Home

def testColumn (f : Nat → Bool) (t : Nat) :=
  ∀u,u<4096 → f (t+u)=Nine.beat 0 u

variable {x y z : Row} {s r : Register} {a : Bool} {m k t : Nat}

theorem Wired.before (g : Wired x z m a s) (h : Wired y z m a r)
    (c : Uniform z) (l : t<receiveTime m) :
    run x t (-948)=run y t (-948) := by
  by_cases b : t<11
  · apply light_cone
    intro i _ p
    have q := (g.west.trans h.west.symm) (i-sourceSite m) (by unfold sourceSite;omega)
    rwa [view,view,show sourceSite m+(i-sourceSite m)=i by omega] at q
  have q := PacketAt.agree c (g.packet (k:=0) (by omega)) (h.packet (k:=0) (by omega))
    (t:=t-11) (Or.inl (by unfold receiveTime at l;omega))
  rwa [←run_add,←run_add,show handoff 0+(t-11)=t by unfold handoff;omega] at q

theorem Wired.opposite (g : Wired x z m a s) (h : Wired y z m a r)
    (c : Uniform z) (l : k≤m) (e : r.answer=(!s.answer)) (t : Nat) :
    monitored x m k t=run y t (-948) := by
  rw [monitored]
  split
  · exact g.before h c (by unfold handoff receiveTime at *;omega)
  have q := PacketAt.agree c (g.inverted l) (h.packet l) (t:=t-handoff k) (Or.inr e.symm)
  rwa [←run_add,show handoff k+(t-handoff k)=t by omega] at q

theorem Wired.sameAlarm (g : Wired x z m a s) (h : Wired y z m a r)
    (c : Uniform z) (l : k≤m) (e : r.answer=(!s.answer)) (t : Nat) :
    testColumn (monitored x m k) t ↔ watch y t := by
  simp only [testColumn,watch,g.opposite h c l e]

def contrast (s : Register) : Register := ⟨false,false,!s.answer⟩

theorem contrast.answer (s : Register) : (contrast s).answer=(!s.answer) := by
  cases s;decide +revert

theorem Wired.veto (g : Wired x decoder m a s) (l : k≤m) (t : Nat) :
    testColumn (monitored x m k) t ↔ t=markTime m ∧ (a && !s.answer)=true := by
  have h := connect.wired m a (contrast s) (fun _ => false)
  rw [g.sameAlarm h decoder.uniform l (contrast.answer s),h.vertical,contrast.answer]

end Rule30.MovingReel
