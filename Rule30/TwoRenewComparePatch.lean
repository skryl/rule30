import Rule30.TwoRenewCompareScan

/-!
Finite patches for any fixed number of fixed-width comparisons.
The moving version reports the first successful index. The
stationary version reports whether the search succeeded.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five (Device State packet Held)
open Feedback.Five.Dwell (profile)
open Feedback.Five.Latch
open Feedback.Five.Latch.Once (pulse)
open Feedback.Control
open Reach.First.Resident (reach)

def load (d : Device) : Row := fun i =>
  if i<0 then Dense.load d.tape profile i
  else if i<8 then (packet 4).testBit i.toNat else false

theorem loaded (d : Device) : d.Live (load d) profile 4 := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i l
  rw [load,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

def extent (d : Device) := reach (939+211*d.cost)
def build (d : Device) : Encoding :=
  Feedback.patch Feedback.period (fun _ => -↑(extent d)) (fun _ => extent d+8)
    (fun _ => load d)

theorem built (d : Device) : (build d).row []=load d := by
  apply Feedback.patched
  · intro i hi
    change i< -↑(extent d) at hi
    have e : 939+211*d.tape.length≤extent d := by unfold extent reach Device.cost;omega
    rw [load,if_pos (by omega),Feedback.Five.Dwell.prefix_tail d.safe i (by omega),
      profile,if_pos (by omega),Recurrent.ground,if_pos (by omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,extent,reach]
    congr 1
    unfold extent reach at hi
    omega
  intro i hi
  change -↑(extent d)+↑(extent d+8:Nat)≤i at hi
  rw [load,if_neg (by omega),if_neg (by omega)]

theorem ready (d : Device) : d.Live ((build d).row []) profile 4 := by
  rw [built];exact loaded d

theorem silent_after (d : Device) (t : Nat) (h : 13*d.cost≤t) :
    ¬pulse ((build d).row []) t := by
  have w := d.run (ready d)
  rw [show t=13*d.cost+(t-13*d.cost) by omega,pulse,Marker.Kind.first.advance]
  exact silent w _

def moving (n : Nat) (f g : Values) (k : Nat) := build (batch n f g k)
def fixed (n : Nat) (f g : Values) (k : Nat) := Reach.Race.Station.encode (batch n f g k) 4
def date (n k : Nat) := 13*(2049*(stride n*k+106))+4

theorem support (n : Nat) (f g : Values) (k : Nat) :
    ((moving n f g k).data []).length=reach (939+211*(stride n*k))+8 ∧
    ((moving n f g k).data []).length≤13365+211*(stride n*k) := by
  simp only [moving,build,Feedback.patch,List.length_ofFn,extent,batch_cost,reach]
  exact ⟨trivial,by omega⟩

theorem report (n : Nat) (f g : Values) (k t : Nat) :
    pulse ((moving n f g k).row []) t ↔ ∃ i, i<k ∧ t=event n i ∧ Earliest n f g i := by
  unfold moving
  by_cases e : t<time n k
  · rw [watch (ready (batch n f g k)) e]
    refine ⟨fun ⟨i,d,r⟩ => ⟨i,?_,d,r⟩,fun ⟨i,_,d,r⟩ => ⟨i,d,r⟩⟩
    apply Nat.lt_of_not_ge
    intro b
    have a : time n k≤time n i := Nat.mul_le_mul_left _ b
    unfold event at d
    omega
  have u : 13*(batch n f g k).cost≤t := by
    rw [batch_cost,←Nat.mul_assoc]
    exact Nat.le_of_not_lt e
  exact iff_of_false (silent_after _ _ u) (fun ⟨_,l,d,_⟩ => e (d.symm ▸ event_lt _ l))

theorem fixed_site (n : Nat) (f g : Values) (k t : Nat) :
    Feedback.Five.detector.fires (run ((fixed n f g k).row []) t) ↔
      t=date n k ∧ ∃ i, i<k ∧ equal (f i) (g i) n=true := by
  rw [fixed,Reach.Race.Station.built,Device.pulse,result,
    show ∀ b, level b true=0 ↔ b=true by decide,passed_iff]
  have e : (batch n f g k).date=date n k := by
    unfold Device.date Device.delay Device.turns date
    rw [batch_cost];omega
  rw [e]

end Rule30.Two.Renewal.Compare
