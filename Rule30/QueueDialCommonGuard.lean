import Rule30.QueueDialCommonGrid

/-!
A fixed finite pattern on the moving strip, tested every ordinary
tick. The guard does not inspect any of the three deciding cells.
Its occurrences, and the three bits at each occurrence, have exact
all-time descriptions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
open Vote (Bits)
open Ruler (frame)
open Plan.Packed (ones ones_bit)

def test (x : Row) (b c : Bool) :=
  guardCells.all fun i => x (pin+↑i)==(template b c).testBit i

def armed (x : Row) :=
  test x false false || test x false true || test x true false || test x true true

def read (x : Row) : Bits := ⟨!x pin,!x (pin+6),x (pin+17)⟩
def mark (x : Row) := armed x && (read x).result

private theorem columnBit (w t i : Nat) (l : i<58) :
    (column w i).testBit (t%span)=true ↔ frame core.x t (pin+↑i)=w.testBit i := by
  rw [observed _ _ l,column]
  cases h : w.testBit i
  · rw [if_neg (by decide),Nat.testBit_xor,ones_bit,
      decide_eq_true (Nat.mod_lt _ (by decide : 0<span))]
    cases (film i).testBit (t%span) <;> decide
  rw [if_pos rfl]

private theorem window (w t : Nat) (xs : List Nat) (u : ∀i∈xs,i<58) :
    (times w xs).testBit (t%span)=true ↔
    ∀i∈xs,frame core.x t (pin+↑i)=w.testBit i := by
  induction xs with
  | nil =>
    rw [times,ones_bit,decide_eq_true (Nat.mod_lt _ (by decide : 0<span))]
    simp
  | cons i xs ih =>
    rw [times,Nat.testBit_and,Bool.and_eq_true,columnBit w t i (u i (by simp)),
      ih (fun j h => u j (by simp [h]))]
    simp

theorem guardTimes (b c : Bool) (t : Nat) :
    test (frame core.x t) b c=true ↔
    date false b c=t%span ∨ date true b c=t%span := by
  have u : ∀i∈guardCells,i<58 := by
    intro i g
    exact List.mem_range.mp (List.mem_filter.mp g).1
  simp only [test,List.all_eq_true,beq_iff_eq]
  rw [←window _ t guardCells u,matchesGuard,expected,Nat.testBit_or,
    Nat.testBit_two_pow,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]

theorem blind {x y : Row} (h : ∀i : Nat, i<58 → i≠0 → i≠6 → i≠17 →
    x (pin+↑i)=y (pin+↑i)) : armed x=armed y := by
  have f (b c : Bool) : test x b c=test y b c := by
    apply Bool.eq_iff_iff.mpr
    simp only [test,List.all_eq_true,beq_iff_eq]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro g
    have a := List.mem_filter.mp g
    have s : i≠0 ∧ i≠6 ∧ i≠17 := by
      simpa [reserved,and_assoc] using a.2
    rw [h i (List.mem_range.mp a.1) s.1 s.2.1 s.2.2]
  rw [armed,armed,f,f,f,f]

theorem schedule (t : Nat) :
    armed (frame core.x t)=true ↔ ∃v : Bits,launch v%span=t%span := by
  simp only [armed,Bool.or_eq_true,guardTimes]
  constructor
  · rintro (((e|e)|e)|e) <;> rcases e with e|e
    · exact ⟨⟨false,false,false⟩,e⟩
    · exact ⟨⟨true,false,false⟩,e⟩
    · exact ⟨⟨false,false,true⟩,e⟩
    · exact ⟨⟨true,false,true⟩,e⟩
    · exact ⟨⟨false,true,false⟩,e⟩
    · exact ⟨⟨true,true,false⟩,e⟩
    · exact ⟨⟨false,true,true⟩,e⟩
    · exact ⟨⟨true,true,true⟩,e⟩
  rintro ⟨⟨a,b,c⟩,r⟩
  change date a b c=t%span at r
  cases a <;> cases b <;> cases c <;> simp [r]

private theorem values (a b c : Bool) (t : Nat) (q : date a b c=t%span) :
    (film 0).testBit (t%span)=(!a) ∧
    (film 6).testBit (t%span)=(!b) ∧
    (film 17).testBit (t%span)=c := by
  have u : (expected b c).testBit (t%span)=true := by
    simp only [expected,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    cases a <;> simp [q]
  have k : date false b c≠date true b c := by cases b <;> cases c <;> decide +kernel
  obtain ⟨x,y,z⟩ := agrees b c
  have f := congrArg (fun n : Nat => n.testBit (t%span)) x
  have g := congrArg (fun n : Nat => n.testBit (t%span)) y
  have h := congrArg (fun n : Nat => n.testBit (t%span)) z
  simp only [Nat.testBit_and,u,Bool.true_and,Nat.testBit_two_pow] at f g h
  refine ⟨?_,?_,?_⟩
  · rw [f,←q]
    cases a <;> simp [k]
  · cases b <;> simp [u] at g ⊢ <;> exact g
  cases c <;> simp [u] at h ⊢ <;> exact h

theorem decoded (v : Bits) (t : Nat) (q : launch v%span=t%span) :
    read (frame core.x t)=v := by
  rcases v with ⟨a,b,c⟩
  obtain ⟨x,y,z⟩ := values a b c t q
  have p (i : Nat) (h : i<58) := observed t i h
  have j := p 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at j
  rw [read,j,x,show pin+6=pin+↑(6:Nat) from rfl,p 6 (by decide),y,
    show pin+17=pin+↑(17:Nat) from rfl,p 17 (by decide),z,Bool.not_not,Bool.not_not]

theorem events (t : Nat) :
    mark (frame core.x t)=true ↔
    ∃v : Bits,launch v%span=t%span ∧ Halts CTS.next CTS.halted (Tri.start v) := by
  rw [mark,Bool.and_eq_true,schedule]
  constructor
  · rintro ⟨⟨v,q⟩,h⟩
    rw [decoded v t q] at h
    exact ⟨v,q,(Tri.verdict v).mpr h⟩
  rintro ⟨v,q,h⟩
  exact ⟨⟨v,q⟩,by rw [decoded v t q];exact (Tri.verdict v).mp h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
