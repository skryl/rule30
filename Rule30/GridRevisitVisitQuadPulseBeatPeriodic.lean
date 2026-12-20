import Rule30.GridRevisitVisitQuadPulseBeatCharge

/-!
One fixed pair of periodic exteriors supports every finite length of conditional recharge. The register position is the only difference between the two initial rows. An arbitrary later return can select either output by assignment at that same moving register.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle
open Three (East western)
open Ruler (frame)
open Twin.Stage
open Charge (bank gains)

def runFrom (b : Bool) := panel b Wake.stock
def repeatTime (m k : Nat) := epoch (152*m) k
def Status (x : Row) (m : Nat) (b : Bool) := Train x (port m) (amount m b) b

variable {x : Row} {b : Bool} {n i m r : Nat} {s : Tape}

theorem unchanged (m : Nat) : bank m Wake.stock=Wake.stock := by
  have u : reserve (8*m) Wake.stock=Wake.stock := by
    have z := Repeat.unpacked (stack (8*m)) Wake.stock
    rw [stack,Field.cycle Wake.stable] at z
    exact z
  rw [bank,u]
  clear u
  induction m with
  | zero => rfl
  | succ m ih => rw [gains,ih,←Wake.copies]

theorem fixed (b : Bool) (m r : Nat) : Armed (runFrom b) m r b Wake.stock := by
  obtain ⟨e,u⟩ := panel_ok b Wake.stock
  exact ⟨e,by rw [runFrom,u,unchanged];exact fun _ _ => rfl⟩

theorem exterior (b : Bool) (i : Nat) :
    runFrom b (-(↑(36+i:Nat)))=Wake.stock i ∧
    runFrom b (-(↑(36+i+152:Nat)))=Wake.stock i ∧
    runFrom b (1+↑i)=Three.phaseBit 4 i ∧ runFrom b (21+↑i)=Three.phaseBit 4 i := by
  obtain ⟨q,p⟩ := panel_ok b Wake.stock
  have d : Wake.stock (i+152)=Wake.stock i := by simp [Wake.stock,Wake.stream]
  refine ⟨congrFun p i,?_,?_,?_⟩
  · rw [Nat.add_assoc];exact (congrFun p (i+152)).trans d
  · rw [runFrom,q.1 _ (by omega),Three.wind,show (1+↑i-1:Int).toNat=i by omega]
  rw [runFrom,q.1 _ (by omega),Three.wind,Three.phaseBit,Three.phaseBit,
    show ((21+↑i-1:Int).toNat%20)=i%20 by omega]

theorem input (b : Bool) : runFrom b=assign (runFrom false) b := by
  have d : ∀b : Bool, ∀r : Fin 36, (word b).testBit r.val=
      if r.val=29 then b else (word false).testBit r.val := by decide +kernel
  funext z
  unfold runFrom assign panel board
  by_cases p : 0<z
  · rw [if_pos p,if_neg (by omega : z≠ -29),if_pos p]
  rw [if_neg p,if_neg p,Rec.concat,Rec.concat]
  by_cases l : (-z).toNat<36
  · simp only [if_pos l,show (z= -29)=((-z).toNat=29) by apply propext;omega]
    exact d b ⟨_,l⟩
  rw [if_neg l,if_neg l,if_neg (by omega : z≠ -29)]

theorem all (b : Bool) (m k : Nat) :
    let y := frame (runFrom b) (repeatTime m k)
    y (-29)=b ∧ Status (frame y (96*m)) m b ∧
    ∀z,Status (frame (assign y z) (96*m)) m z := by
  have v := (fixed b m 0).repeat k
  rw [Nat.add_zero] at v
  exact ⟨v.1.pin,v.send.2.1,fun z => (v.change z).send.2.1⟩

theorem Status.raw (h : Status x m b) (l : 0<m) :
    frame x 8 (2-↑(port m))=(!b) := by
  have e : trit x (port m) 8=(if b then cold else warm) := by
    cases b with
    | true => exact h 8 (by change 8<12;decide)
    | false =>
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.add_comm]
      rw [Status,Train,amount,if_neg (by decide),Nat.add_comm 1 q,stack,append_train,
        List.reverse_append,List.append_assoc] at h
      exact h 8 (by rw [List.length_append,List.length_reverse,Field.train_size];omega)
  rw [trit,Growth.triple] at e
  cases b <;> split at e <;> simp_all <;> split at e <;> simp_all

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
