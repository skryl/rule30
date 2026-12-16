import Rule30.DoubleRelayLampFrame

/-! A single seed supports three independent all-tick tests for emptiness
and all live heads. None of the tests reads the command tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open PeriodTest.Pulse

theorem pulses {x : Nat → Row} {s : Nat → State} (a : FiveRead.Emissions x s) :
    Packets (fun t => x t (-535)) s := by
  intro i
  obtain ⟨p,n,y,b,e⟩ := a i
  exact ⟨p,n,y,b,fun t l u => congrFun (e t l u) (-535)⟩

namespace Book

variable {p : CTS.Program} (c : Badge.Book p) (q : State)

def row := input c.program q
def probe := FiveRead.read (run (row c q))

theorem compiled {n r : Nat} (h : c.Periodic n r) (g : Word → State)
    (u : g (c.word 0 q)=q) : (compile c.program n r g).row (c.word 0 q)=row c q := by
  rw [encoded (c.repeats h),u];rfl

theorem exterior (y : State) (j : Int) (a : j< -2 ∨ 31<j) :
    row c q j=row c y j := Stream.exterior _ _ _ _ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

theorem track : FiveRead.Emissions (run (row c q)) (data c.program (c.state q)) := by
  have a := FiveRead.track (path (c.execute q))
  rw [Badge.Book.state] at a
  exact a

theorem heads (b : Bool) (t : Nat) :
    head b (probe c q) t ↔ ∃ i,t=date i ∧ (c.source q i).tape.head?=some b := by
  simp only [probe,frames (track c q).view,c.heads,fun i => (c.tracks q i).1]

theorem drained (i : Nat) : c.state q i=0 ↔ CTS.halted (c.source q i) := by
  rw [CTS.halted,(c.tracks q i).1,c.empty]

theorem signal (t : Nat) :
    bell (probe c q) t ↔ ∃ j,0<j ∧ t=6566*j+1702 ∧ CTS.halted (c.source q (j/3)) := by
  simp only [probe,empty (track c q).view,drained]

theorem raw (t : Nat) :
    rise (Beat.trace (row c q)) t ↔
      ∃ j,0<j ∧ t=6566*j+1253 ∧ CTS.halted (c.source q (j/3)) := by
  have a := (pulses (track c q)).view.rise t
  change rise (Beat.trace (row c q)) t ↔ _ at a
  simp only [a,vacant,drained]

theorem spatial (t : Nat) :
    emptyAlarm.fires (run (row c q) t) ↔
      ∃ j,t=6566*j+1118 ∧ CTS.halted (c.source q (j/3)) := by
  have a := (path (c.execute q)).detect 0 t
  rw [Badge.Book.state] at a
  change emptyAlarm.fires (run (row c q) t) ↔ _ at a
  simp only [a,Serial.seenTime,vacant,drained]

theorem agree (t : Nat) :
    rise (Beat.trace (row c q)) t ↔ bell (probe c q) (t+449) := by
  simp only [raw,signal]
  apply exists_congr
  intro i
  have a : (t=6566*i+1253)=(t+449=6566*i+1702) := propext (by omega)
  rw [a]

theorem correct :
    (∃ t, bell (probe c q) t) ↔ Halts CTS.next CTS.halted (c.initial q) := by
  simp only [signal]
  constructor
  · rintro ⟨_,j,_,_,h⟩;exact ⟨_,h⟩
  rintro ⟨i,h⟩
  exact ⟨_,3*i+1,by omega,rfl,by rwa [show (3*i+1)/3=i by omega]⟩

theorem first (i : Nat) (l : 0<i) :
    let t := 19698*i+1702
    (bell (probe c q) t ∧ ∀ u,u<t → ¬bell (probe c q) u) ↔
      CTS.halted (c.source q i) ∧ ∀ j,j<i → ¬CTS.halted (c.source q j) := by
  simp only [signal]
  constructor
  · rintro ⟨⟨j,_,e,h⟩,v⟩
    refine ⟨by rwa [show i=j/3 by omega],?_⟩
    intro r u b
    exact v _ (by omega : 6566*(3*r+1)+1702<_) ⟨_,by omega,rfl,
      by rwa [show (3*r+1)/3=r by omega]⟩
  rintro ⟨h,v⟩
  exact ⟨⟨3*i,by omega,by omega,by rwa [show 3*i/3=i by omega]⟩,
    fun u a ⟨j,_,e,h⟩ => v (j/3) (by omega) h⟩

end Book

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
