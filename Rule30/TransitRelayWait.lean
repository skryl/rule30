import Rule30.TransitRelayIssue

/-!
Each gate result reaches a scan of ray zero. Three intervening
rounds at most are needed. All of them preserve the computed
result at the common output and leave the upper word intact.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open HeadContact (Reaches)

def Bits.wait (d : Bits) := 3-d.phase
def Bits.lastPhase (b : Bool) : Bits := ⟨true,false,b⟩
def time (g : Gate) (d : Bits) := delay g+3+256*d.wait

variable (d : Bits)

theorem Bits.bounds : d.phase≤3 ∧ d.wait≤3 := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem Bits.endPhase : d.active=true ↔ d.phase=3 := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem Bits.wait_mix (g : Gate) : (d.mix g).wait=d.wait := rfl

theorem Bits.end_slot : d.slot+d.wait=(lastPhase d.t).slot := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

namespace State
variable (s : State) (g : Gate)

theorem pay :
    s.iter g s.bits.wait=⟨(Bits.lastPhase (s.out g).t).mix g,s.high⟩ := by
  apply same _ g
  rw [s.rank_iter,rank,rank]
  simp only [out,Bits.cancel]
  rw [← Bits.end_slot]
  unfold Bits.wait Bits.phase Bits.mix
  simp only
  omega

theorem pay_result :
    (s.iter g s.bits.wait).out g=Bits.lastPhase (s.out g).t := by
  rw [s.pay,out];exact Bits.cancel ..

theorem before {k : Nat} (h : k<s.bits.wait) :
    (s.iter g k).high=s.high ∧ ¬((s.iter g k).out g).active=true := by
  have a : (s.out g).phase=s.bits.phase := rfl
  have b := ((s.iter g k).out g).bounds.1
  have c := s.rank_iter g k
  rw [rank,rank,Bits.slot,Bits.slot,a] at c
  have d := s.bits.bounds.1
  unfold Bits.wait at h
  rw [Bits.endPhase]
  cases u : (s.out g).t <;> cases v : ((s.iter g k).out g).t <;> simp [u,v] at c <;> omega

theorem commits :
    (s.iter g (s.bits.wait+1)).high=s.high+(s.out g).t.toNat := by
  rw [iter,next,s.pay_result,s.pay]
  simp [Bits.go,Bits.active,Bits.lastPhase]

theorem sample (k : Nat) :
    frame (s.encode g) (delay g+3+256*k)=(s.iter g k).scan g := by
  rw [Nat.add_comm _ (256*k),Ruler.add,s.forever,Ruler.add,scan,result]

theorem release :
    let z := frame (s.encode g) (time g s.bits)
    Reaches z 4 4 ∧ z 0= !(s.out g).t ∧ HeadContact.write z 4 4=(s.out g).t ∧
    signal z=(s.out g).t := by
  let y := s.iter g s.bits.wait
  have h : Merged (y.result g) (Bits.lastPhase (s.out g).t) := by
    rw [← s.pay_result]
    exact (y.ready g).merge
  have on : (Bits.lastPhase (s.out g).t).active=true := rfl
  dsimp only
  rw [time,s.sample]
  exact ⟨h.armed.mpr on,(h.delivers on).1,(h.delivers on).2,
    h.signal.trans (by simp [Bits.lastPhase,Bits.go,Bits.active])⟩

end State
end Rule30.Transit.Relay
