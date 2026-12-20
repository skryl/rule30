import Rule30.LampStopQuintWakeTravel

/-!
The live orbit supplies two copies of the same conjunction. On a
counterfactual copy, changing just one of them steers the later clock
while leaving the data bit intact. The new phase persists forever.
A literal control can also be installed at the start of a computation.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

variable {x : Row} {j : Int} {b : Bool} {i : Index}

def mid62 : Bool → Bool → Nat
  | false,false => 0xbca66883d6d4aa7cca0a42e102dc569922531003af254413
  | false,true => 0x7cfc07dbf425e247d5fad2e102dc569922531003af254413
  | true,false => 0xb2c86f63ec3278c9c0140237ae5990f28310298fa0605e93
  | true,true => 0x4047c4de91a287b99d7fc0f1a445da7fc310298fa0605e93
def mid66 : Bool → Bool → Nat
  | false,false => 0xf732a2cd361bcd7e06f7d2e102dc569922531003af254413
  | false,true => 0x4c1d49c4b1be75b7ff40780682dc569922531003af254413
  | true,false => 0x92303e920763ffd7c87fc0f1a445da7fc310298fa0605e93
  | true,true => 0xa4eba5e472542052f5c280f1a445da7fc310298fa0605e93

private theorem einvert : ∀u t, travel 192 (mid62 u (lo t)) 5
      (size u t) (word u t ^^^ 2^62)=true := by decide +kernel
private theorem finvert : ∀u c, travel (span u (!(u && c))) (mark u (!(u && c))) 5
      192 (mid62 u c)=true := by decide +kernel

private theorem eload : ∀u t, travel 192 (mid66 u (lo t)) 6
      (size u t) (word u t ^^^ 2^66)=true := by decide +kernel
private theorem fload : ∀u c, travel (span u u) (mark u u) 6
      192 (mid66 u c)=true := by decide +kernel

theorem Live.invert (h : Live x j b i) :
    Pair (run (flip x (j+62)) 900) (j-300) b (!(b && lo i)) := by
  have m := Patch.travel (Patch.flip h 62) (einvert b i)
  rw [show 900=450+450 by decide,run_add,
    show j-300=j-150-150 by omega]
  have a := Patch.travel m (finvert b (lo i))
  rw [show 90*5=450 by rfl,show (30:Int)*↑(5:Nat)=150 by rfl] at a
  exact a

theorem Live.load (h : Live x j b i) :
    Pair (run (flip x (j+66)) 1080) (j-360) b b := by
  have m := Patch.travel (Patch.flip h 66) (eload b i)
  rw [show 1080=540+540 by decide,run_add,
    show j-360=j-180-180 by omega]
  have a := Patch.travel m (fload b (lo i))
  rw [show 90*6=540 by rfl,show (30:Int)*↑(6:Nat)=180 by rfl] at a
  exact a

theorem Live.select (h : Live x j b i) (d : Bool) :
    Pair (run (set x (j+66) d) 1080) (j-360) b (if d then b else lo i) := by
  rw [set_eq,h.pair.probes.2.2.2]
  split
  · have e : (if d then b else lo i)=(lo i ^^ (12%2==1)) := by
      cases d <;> cases b <;> cases i' : lo i <;> simp_all
    rw [e];exact h.pair.visit 12
  · have e : (if d then b else lo i)=b := by
      cases d <;> cases b <;> cases i' : lo i <;> simp_all
    rw [e];exact h.load

theorem Live.clear (h : Live x j b i) (d : Bool) :
    Pair (run (set x (j+62) d) 900) (j-300) b (d || (lo i && !b)) := by
  rw [set_eq,h.pair.probes.2.2.1]
  split
  · have e : (d || (lo i && !b))=(lo i ^^ (10%2==1)) := by
      cases d <;> cases b <;> cases i' : lo i <;> simp_all
    rw [e];exact h.pair.visit 10
  · have e : (d || (lo i && !b))=(!(b && lo i)) := by
      cases d <;> cases b <;> cases i' : lo i <;> simp_all
    rw [e];exact h.invert

end Rule30.LampStop.Quint.Wake
