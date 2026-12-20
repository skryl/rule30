import Rule30.BobbinRelayRailTwentyThreeParallelSocket

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The rising-edge socket, one tick after a low input and its low
neighbor. A single change to the generated bit at this instant
changes the launch, leaving the selected western suffix untouched.
-/

namespace Socket
open Fifteen Branch Pick Short Twin Stage Race Growth
open Carry Shadow.Control Counter

def waiting (s : Tape) :=
  Rec.concat (Nat.testBit 0x4848) 17 (Repeat.unscan (Pick.pulse.take 3) s)

variable {x y s : Tape} {n : Nat}

theorem wait (d : drop x (n+2)=stock .noRise s)
    (a : x n=false) (b : x (n+1)=false) :
    drop (push x) (n+2)=waiting s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  have h := Repeat.before x (n+2) 1
  change drop (push x) (n+2)=fill (state (push x) (n+2)) _ at h
  have p := Repeat.before x (n+19) 1
  change drop (push x) (n+19)=fill (state (push x) (n+19)) _ at p
  rw [Growth.decode,a,b,d] at h
  rw [Twin.emit w,e] at p
  have v : drop (push x) (n+19)=Repeat.unscan (Pick.pulse.take 3) s := by
    change _=fill hot (Repeat.unscan [cold,hot,cold,hot] s) at p
    rw [p]
    simp only [Repeat.unscan,Repeat.fillSend]
    rfl
  funext i
  by_cases l : i<17
  · have r : Window (push x) (n+2) 17 (Repeat.nextBits cold (code .noRise)).testBit := by
      have t := Twin.move w
      rw [Growth.decode,a,b] at t
      exact t
    have k (j : Fin 17) : (Repeat.nextBits cold (code .noRise)).testBit j.val=
        Nat.testBit 0x4848 j.val := by decide +revert +kernel
    rw [waiting,Rec.concat,if_pos l]
    exact (r _ l).trans (k ⟨i,l⟩)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 17≤i by omega)
  rw [waiting,Rec.concat,if_neg (by omega),show 17+j-17=j by omega,
    drop,show n+2+(17+j)=n+19+j by omega]
  exact congrFun v j

theorem resume (d : drop y (n+2)=waiting s) :
    Primed (steps y 3) (n+19) Pick.pulse 0 (Turn.lead (!y (n+1))) ∧
    drop (steps y 3) (n+19)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  have g (p : Carry) : walk [p] (Nat.testBit 0x4848) 17=[hot] := by
    cases p <;> decide +kernel
  have t : trace y (n+19) 1=[hot] :=
    (w.sweep (show trace y (n+2) 1=[state y (n+2)] from rfl)).trans (g _)
  have c (p : Carry) :
      free 15 (Range.pack (Repeat.nextBits p 0x4848) 15)
        (hot::cold::Turn.lead (!p.bit))=true := by cases p <;> decide +kernel
  have u : Future y (n+19) ((Pick.pulse.take 3).reverse++Turn.lead (!y (n+1))) := by
    have h := free_ok (Range.inside (Twin.move w)) (c _)
    have r : (state (push y) (n+2)).bit=y (n+1) := congrFun (RingScan.recover y) _
    rw [r] at h
    exact future_cons.mpr ⟨(Twin.emit w).trans rfl,h⟩
  obtain ⟨h,f⟩ := Live.split u
  change trace (steps y 3) (n+19) 3=Pick.pulse.take 3 at h
  refine ⟨⟨rfl,?_,rfl,f⟩,?_⟩
  · rw [show 4=3+1 from rfl,Profile.join,reverse_cancel,h,t]
    rfl
  · rw [Repeat.before,h,e,Repeat.packed]

theorem diagnostic (d : drop x (n+2)=stock .noRise s)
    (a : x n=false) (b : x (n+1)=false) (v : Bool) :
    let y := RingScan.replace (push x) (n+1) v
    Primed (steps y 3) (n+19) Pick.pulse 0 (Turn.lead (!v)) ∧
    drop (steps y 3) (n+19)=s := by
  have h : drop (RingScan.replace (push x) (n+1) v) (n+2)=waiting s := by
    rw [←wait d a b]
    funext i
    rw [drop,RingScan.replace,if_neg (by omega)]
    rfl
  have z := resume h
  rw [show RingScan.replace (push x) (n+1) v (n+1)=v from if_pos rfl] at z
  exact z

end Socket

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
