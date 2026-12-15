import Rule30.CompassBellApertureSevenSoundCensusLoad

/-! No logarithmic bracket. Every positive word with n ordinary
data bits and one selector stops at exactly 24n+61 commands,
regardless of how many times its generated population halves. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag (Bits)
open Transfer (ones negate)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path renaming live → realPath

def index (n : Nat) := length n+8*(n+1)+13
def initial (v : Bits) (b : Bool) :=
  cfg 0 (pad (zeros v b)++tape (number v b))

variable (v : Bits) (b : Bool)

theorem bound : 2≤number v b ∧ number v b+zeros v b=v.length+3 := by
  have h := Transfer.both (data v b)
  rw [show (data v b).length=v.length+1 from rfl] at h
  unfold number zeros;omega

theorem loading : step (ready v b) (length v.length)=initial v b := by
  have e : ones (negate (side v b))=zeros v b := by
    rw [side,prelude,zeros,data]
    split <;> simp [negate,ones]
  have f : ones (data v b++[true])=number v b-1 := by
    rw [Transfer.sum,show ones [true]=1 from rfl,number];omega
  have l : length v.length=8*(side v b).length+8*(data v b++[true]).length+8 := by
    rw [sideLength,List.length_append,show (data v b).length=v.length+1 from rfl,
        show [true].length=1 from rfl]
    unfold length;omega
  change step (cfg 0 (requests _++(slots _++(quiet++D)))) _=_
  rw [l,add,add,requestAll,e,List.append_assoc,fill,f,List.append_assoc,
    show 8=4+4 from rfl,add,List.append_assoc quiet,zero,endEven,initial,tape,List.append_assoc]

theorem generated :
    step (initial v b) (8*zeros v b)=active (number v b) := drain _ _

theorem enough : 8*zeros v b≤(initial v b).tape.length := by
  change _≤(pad _++_).length
  rw [List.length_append,sizePad];omega

theorem accepted (h : Power (number v b)) :
    Stops (ready v b) (index v.length) := by
  obtain ⟨d,e⟩ := h
  have u := bound v b
  rw [show index v.length=length v.length+(8*zeros v b+commands d)
    by unfold index commands;omega]
  apply combine (Nat.le_of_eq (full v b).symm)
  rw [loading]
  apply combine (enough v b)
  rw [generated,e];exact drained d

theorem rejected (h : ¬Power (number v b)) :
    Alive (ready v b) ∧ Late (ready v b) := by
  apply continues (Nat.le_of_eq (full v b).symm)
  rw [loading]
  apply continues (enough v b)
  rw [generated]
  exact safe _ (by have := bound v b;omega) h

theorem decision : Halts CTS.next CTS.halted (ready v b) ↔ Power (number v b) := by
  constructor
  · rintro ⟨i,h⟩
    exact Classical.byContradiction fun g => (rejected v b g).1 i h
  intro h
  exact ⟨_,(accepted v b h).1⟩

theorem liveTo : realPath program (raw v b) (index v.length) := by
  by_cases h : Power (number v b)
  · exact (accepted v b h).2
  exact fun i _ => (rejected v b h).1 i

theorem parityBit : (parity v).toNat=ones v%2 := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [parity,ones]
    cases c <;> cases h : parity v <;>
      simp only [h,Bool.toNat_false,Bool.toNat_true,Bool.xor_false,Bool.xor_true,
        Bool.not_false,Bool.not_true] at * <;> omega

theorem aligned : b=parity v ↔ number v b%2=0 := by
  rw [number,data,ones]
  have h := parityBit v
  cases b <;> cases e : parity v <;> rw [e] at h <;> simp at h ⊢ <;> omega

theorem evenCount (h : Power (number v b)) : b=parity v := by
  rw [aligned]
  obtain ⟨d,e⟩ := h
  cases d with
  | zero => have := bound v b;rw [Nat.pow_zero] at e;omega
  | succ d => rw [e,Nat.pow_succ];omega

theorem decomposed :
    Power (number v b) ↔ b=parity v ∧ Power (number v (parity v)) := by
  constructor
  · intro h;have u := evenCount v b h;exact ⟨u,u ▸ h⟩
  rintro ⟨rfl,g⟩;exact g

end Rule30.Watched.Control.Seven.Edge.Sound.Census
