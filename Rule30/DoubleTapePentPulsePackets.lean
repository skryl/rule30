import Rule30.DoubleTapePentPulse
import Rule30.DoubleTapePentFlashRun

/-! A packet may be replaced at a write. The same four-sample test works
if each resulting answer is valid and runs untouched to the return.
This covers even an intervention in the middle of a detector window. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace strip)
variable {s : Nat → State} {f g : Nat → Bool}

def Packets (f : Nat → Bool) (s : Nat → State) :=
  ∀ i, ∃ (p : Stream) (n : Nat) (x : Row), Answer x (Stream.tape p n) (s i) ∧
    ∀ t,1118≤t → t<6566 → f (6566*i+t)=trace x (t-663)

theorem Packets.view (h : Packets f s) : View f s := by
  intro i t l u
  obtain ⟨p,n,x,a,e⟩ := h i
  rw [e t l u]
  exact a.late (Stream.supply p n) l u

theorem Packets.replace {r : Nat → State} {m : Nat}
    (h : Packets f s) (a : ∀ i<m, ∀ t,1118≤t → t<6566 → g (6566*i+t)=f (6566*i+t))
    (b : ∀ j, ∃ (p : Stream) (n : Nat) (x : Row), Answer x (Stream.tape p n) (r j) ∧
      ∀ t,1118≤t → t<6566 → g (6566*(m+j)+t)=trace x (t-663)) :
    Packets g (fun i => if i<m then s i else r (i-m)) := by
  intro i
  dsimp only
  by_cases l : i<m
  · rw [if_pos l]
    obtain ⟨p,n,x,d,e⟩ := h i
    exact ⟨p,n,x,d,fun t lo hi => (a i l t lo hi).trans (e t lo hi)⟩
  rw [if_neg l]
  have z := b (i-m)
  rwa [Nat.add_sub_of_le (by omega)] at z

theorem clock {p : Stream} (h : Flash.Regular 10 p) (q : State) (t : Nat) :
    complete (trace (Stream.input p q)) t ↔
      ∃ u,t=u+4916 ∧ (Flash.alarm 10 0).fires (run (Stream.input p q) u) := by
  rw [(view h q).complete]
  constructor
  · rintro ⟨i,d,e⟩
    exact ⟨6566*i+1118,by omega,(Flash.live h (by decide) q 0 _).mpr ⟨i,rfl,e⟩⟩
  rintro ⟨u,d,g⟩
  obtain ⟨i,v,e⟩ := (Flash.live h (by decide) q 0 u).mp g
  change u=6566*i+1118 at v
  exact ⟨i,by omega,e⟩

theorem detects {p : Stream} (h : Flash.Regular 10 p) (q : State) :
    (∃ t,complete (trace (Stream.input p q)) t) ↔
      (Flash.alarm 10 0).eventually (Stream.input p q) := by
  constructor
  · rintro ⟨t,d⟩
    obtain ⟨u,_,e⟩ := (clock h q t).mp d
    exact ⟨u,e⟩
  rintro ⟨u,e⟩
  exact ⟨_,(clock h q _).mpr ⟨u,rfl,e⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest.Pulse
