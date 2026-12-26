import Rule30.SuccinctWestPairScan
import Rule30.SuccinctCode
import Rule30.SuccinctSeed

/-! A compact physical spelling of each slot. The right edge of
the finite segment is fixed. An arbitrary list of pairs may be
spelled east to west using the same two outward periods. -/
namespace Rule30.Succinct.West.Wave.Pair
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Rule30.run

def sample (u v : Bool) (i : Nat) :=
  if i=9 then u else if i=10 then v else pattern 4 15 ↑i
def unit (u v : Bool) := Word.lit (List.ofFn (fun i : Fin 67 => sample u v i.val))
def tile (u v : Bool) := Word.join (unit u v) (.copies 127 (unit true true))

theorem field (u v : Bool) (i : Nat) (l : i<67) :
    (unit u v).bit i=sample u v i := by
  rw [unit,Word.bit,Word.lookup,List.getElem?_ofFn,dif_pos l]
  rfl

theorem fill (i : Nat) : sample true true i=pattern 4 15 ↑i := by
  unfold sample
  split
  · subst i;rfl
  split
  · subst i;rfl
  rfl

theorem width (u v : Bool) : (tile u v).width=8576 := by
  simp [tile,unit,Word.width]

theorem cost (u v : Bool) : (tile u v).code.length=187 := by
  simp only [tile,unit,Word.code,List.length_ofFn,List.length_cons,List.length_append,
    number_length]
  have r (n : Nat) (l : 64≤n) (a : n<128) : n.log2=6 := by
    have z : 6≤n.log2 := (Nat.le_log2 (by omega)).2 l
    have d : ¬7≤n.log2 := fun e => Nat.not_le.mpr a ((Nat.le_log2 (by omega)).1 e)
    omega
  rw [r 67 (by decide) (by decide),r 127 (by decide) (by decide)]

theorem bitAt (u v : Bool) (i : Nat) (l : i<8576) :
    (tile u v).bit i=sample u v i := by
  have a (s t : Bool) : (unit s t).width=67 := by simp [unit,Word.width]
  by_cases h : i<67
  · rw [tile,Word.bit,Word.lookup,a,if_pos h]
    exact field u v i h
  rw [tile,Word.bit,Word.lookup,a,if_neg h]
  change (Word.copies 127 (unit true true)).bit (i-67)=_
  rw [Word.copies_bit _ _ _ (by rw [a];omega),a,field _ _ _ (by omega),fill,
    sample,if_neg (by omega),if_neg (by omega),pattern,pattern]
  change Barrier.blue.testBit ((((15:Int)+↑((i-67)%67:Nat))%67).toNat)=
      Barrier.blue.testBit ((((15:Int)+↑i)%67).toNat)
  congr 2
  omega

def boundary (k : Nat) := left k+8576
def west : Period := ⟨List.ofFn (fun i : Fin 67 => pattern 4 15 (-1-↑i.val)),by simp⟩
def eastTail : Period := ⟨List.ofFn (fun i : Fin 67 => pattern 4 15 ↑i.val),by simp⟩
def boot (k : Nat) (w : Word) : Seed := ⟨boundary k-↑w.width,w⟩

theorem boundaryBit (k : Nat) (i : Int) : stock (boundary k+i)=pattern 4 15 i := by
  rw [boundary,Int.add_assoc,align,pattern,pattern]
  change Barrier.blue.testBit (((15+(8576+i))%67).toNat)=
    Barrier.blue.testBit (((15+i)%67).toNat)
  congr 2
  omega

theorem before (k : Nat) (j : Nat) : west.read j=stock (boundary k-1-↑j) := by
  rw [show boundary k-1-↑j=boundary k+(-1-↑j) by omega,boundaryBit]
  simp only [west,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn,pattern]
  change Barrier.blue.testBit ((((15:Int)+(-1-↑(j%67:Nat)))%67).toNat)=
    Barrier.blue.testBit ((((15:Int)+(-1-↑j))%67).toNat)
  congr 2
  omega

theorem after (k : Nat) (j : Nat) : eastTail.read j=stock (boundary k+↑j) := by
  rw [boundaryBit]
  simp only [eastTail,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn,pattern]
  change Barrier.blue.testBit ((((15:Int)+↑(j%67:Nat))%67).toNat)=
    Barrier.blue.testBit ((((15:Int)+↑j)%67).toNat)
  congr 2
  omega

end Rule30.Succinct.West.Wave.Pair
