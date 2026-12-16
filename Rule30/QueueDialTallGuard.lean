import Rule30.QueueDialTallClock
import Rule30.QueueDialVoteTime

/-!
The full 71-site device. A fixed list of masked patterns drives
a strobe. Its 68 observed cells exclude all three voting inputs.
The remaining three cells decide the output. No timer is used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
open Vote (Bits)
open Ruler (frame)

def label (x : Row) (v : Bits) :=
  Common.test x v.b v.c &&
  (List.range 13).all fun i => x (base+↑i)==(key v).testBit i

def strobe (x : Row) := Vote.cube.any (label x)
def signal (x : Row) := strobe x && (Common.read x).result

private theorem ready (v : Bits) (t : Nat) :
    label (frame Common.core.x t) v=true ↔
    Common.test (frame Common.core.x t) v.b v.c=true ∧
    matchAt v (t%Common.cycle)=true := by
  simp only [label,Bool.and_eq_true,matchAt,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p,fun i h => (lower t i h).symm.trans (q i h)⟩
  rintro ⟨p,q⟩
  exact ⟨p,fun i h => (lower t i h).trans (q i h)⟩

private theorem narrow (v : Bits) (d : Bool) (t : Nat)
    (h : Common.date d v.b v.c=t%Common.span) :
    matchAt v (t%Common.cycle)=true ↔ t%Common.cycle=Common.launch v := by
  let i := (t%Common.cycle)/Common.span
  have l : i<16 := by unfold i Common.cycle Common.span;omega
  have z := tested.2.2.2 v.a v.b v.c d ⟨i,l⟩
  have u : carry ⟨d,v.b,v.c⟩ i=t%Common.cycle := by
    unfold carry i
    unfold Common.date at h
    rw [h]
    unfold Common.cycle Common.span
    omega
  change matchAt v (carry ⟨d,v.b,v.c⟩ i)=(carry ⟨d,v.b,v.c⟩ i==Common.launch v) at z
  rw [u] at z
  rw [z,beq_iff_eq]

theorem selected (v : Bits) (t : Nat) :
    label (frame Common.core.x t) v=true ↔ t%Common.cycle=Common.launch v := by
  rw [ready,Common.guardTimes]
  constructor
  · rintro ⟨q,p⟩
    rcases q with h|h
    · exact (narrow v false t h).mp p
    exact (narrow v true t h).mp p
  intro h
  have r : Common.date v.a v.b v.c=t%Common.span := by
    change Common.launch v%Common.span=t%Common.span
    unfold Common.cycle at h
    unfold Common.span
    omega
  refine ⟨?_,(narrow v _ t r).mpr h⟩
  cases e : v.a <;> rw [e] at r <;> simp [r]

theorem allTimes (t : Nat) :
    strobe (frame Common.core.x t)=true ↔ ∃v,t%Common.cycle=Common.launch v := by
  simp only [strobe,List.any_eq_true,selected]
  constructor
  · rintro ⟨v,_,h⟩;exact ⟨v,h⟩
  rintro ⟨v,h⟩
  exact ⟨v,by rcases v with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide,h⟩

theorem output (t : Nat) :
    signal (frame Common.core.x t)=true ↔
    ∃v,t%Common.cycle=Common.launch v ∧ Halts CTS.next CTS.halted (Tri.start v) := by
  have p (v : Bits) (h : t%Common.cycle=Common.launch v) :
      Common.read (frame Common.core.x t)=v :=
    Common.decoded v t (by unfold Common.cycle at h;unfold Common.span;omega)
  rw [signal,Bool.and_eq_true,allTimes]
  constructor
  · rintro ⟨⟨v,q⟩,r⟩
    rw [p v q] at r
    exact ⟨v,q,(Tri.verdict v).mpr r⟩
  rintro ⟨v,q,h⟩
  exact ⟨⟨v,q⟩,by rw [p v q];exact (Tri.verdict v).mp h⟩

theorem first (v : Bits) :
    let t := Common.launch v
    let y := frame Common.core.x t
    label y v=true ∧ (∀i<t,label (frame Common.core.x i) v=false) ∧
      strobe y=true ∧ Common.read y=v ∧
      (signal y=true ↔ Halts CTS.next CTS.halted (Tri.start v)) := by
  have l := Common.bounded v
  have s := (allTimes (Common.launch v)).mpr ⟨v,Nat.mod_eq_of_lt l⟩
  have r := Common.decoded v (Common.launch v) rfl
  refine ⟨(selected _ _).mpr (Nat.mod_eq_of_lt l),?_,s,r,?_⟩
  · intro i h
    rw [←Bool.not_eq_true,selected,Nat.mod_eq_of_lt (by omega : i<Common.cycle)]
    omega
  rw [signal,s,r,Bool.true_and,Tri.verdict]

theorem blind {x y : Row} (h : ∀i : Nat, i<71 → i≠13 → i≠19 → i≠30 →
    x (base+↑i)=y (base+↑i)) : strobe x=strobe y := by
  have p : label x=label y := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [label,Bool.and_eq_true,Common.test,List.all_eq_true,List.mem_range,beq_iff_eq]
    have u (i : Nat) (g : i∈Common.guardCells) :
        x (Common.pin+↑i)=y (Common.pin+↑i) := by
      have z := List.mem_filter.mp g
      have k := List.mem_range.mp z.1
      have r : i≠0 ∧ i≠6 ∧ i≠17 := by simpa [Common.reserved,and_assoc] using z.2
      rw [show Common.pin+↑i=base+↑(13+i:Nat) by unfold base;omega]
      exact h _ (by omega) (by omega) (by omega) (by omega)
    have a (i : Nat) (k : i<13) : x (base+↑i)=y (base+↑i) :=
      h i (by omega) (by omega) (by omega) (by omega)
    constructor
    · rintro ⟨b,c⟩
      exact ⟨fun i g => (u i g).symm.trans (b i g),fun i g => (a i g).symm.trans (c i g)⟩
    rintro ⟨b,c⟩
    exact ⟨fun i g => (u i g).trans (b i g),fun i g => (a i g).trans (c i g)⟩
  rw [strobe,strobe,p]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
