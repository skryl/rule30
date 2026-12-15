import Rule30.DoubleTapePentPulsePackets
import Rule30.DoubleRelaySerialEdit

/-! The same four-sample recognizer covers every pair of appendants,
every start, and a single intervention at any later regeneration. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Column
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
open PeriodTest.Pulse

def alarmTime (n : Nat) := 6566*n+6034
def changed (d : Data) (k t : Nat) := edited d k t (-535)

theorem view (d : Data) (b : Bool) :
    Packets (trace (input d b)) (result d b) := by
  intro i
  refine ⟨script d,i+1,_,written d b i,?_⟩
  intro t l u
  rw [trace,trace,←run_add,show writeTime i+(t-663)=6566*i+t by unfold writeTime;omega]

theorem changedView (d : Data) (k : Nat) :
    Packets (changed d k) (fun i => if i<k*turns d then result d true i
      else result d false (i-k*turns d)) := by
  apply (view d true).replace (r:=result d false) (m:=k*turns d)
  · intro i lt t l u
    rw [changed,edited,splice,if_pos (by unfold date writeTime;omega)]
    rfl
  intro j
  refine ⟨script d,k*turns d+j+1,_,(moved d k).track j,?_⟩
  intro t l u
  rw [changed,edited,splice,if_neg (by unfold date writeTime;omega),
    show 6566*(k*turns d+j)+t-date d k=6566*j+(t-663) by unfold date writeTime;omega,run_add]
  rfl

theorem events (d : Data) (b : Bool) (t : Nat) :
    complete (trace (input d b)) t ↔ b=false ∧ ∃ i,t=alarmTime (short d+i) := by
  rw [(view d b).view.complete]
  constructor
  · rintro ⟨i,e,v⟩
    obtain ⟨r,l⟩ := (exhausted d b i).mp v
    exact ⟨r,i-short d,by rwa [Nat.add_sub_of_le l]⟩
  rintro ⟨r,i,e⟩
  exact ⟨_,e,(exhausted _ _ _).mpr ⟨r,by omega⟩⟩

theorem correct (d : Data) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial (tag d) [b,true]) ↔
      ∃ t,complete (trace ((encoder d).row [b,true])) t := by
  rw [built,halts]
  constructor
  · intro h;exact ⟨_,(events d b _).mpr ⟨h,0,rfl⟩⟩
  rintro ⟨t,e⟩;exact ((events _ _ _).mp e).1

theorem afterEdit (d : Data) (k t : Nat) :
    complete (changed d k) t ↔ ∃ i,t=alarmTime (k*turns d+short d+i) := by
  rw [(changedView d k).view.complete]
  constructor
  · rintro ⟨n,e,v⟩
    split at v
    · exact absurd ((exhausted _ _ _).mp v).1 (by decide)
    have h := ((exhausted _ _ _).mp v).2
    exact ⟨n-(k*turns d+short d),by rw [Nat.add_sub_of_le (by omega)];exact e⟩
  rintro ⟨i,e⟩
  refine ⟨_,e,?_⟩
  rw [if_neg (by omega)]
  exact (exhausted _ _ _).mpr ⟨rfl,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Column
