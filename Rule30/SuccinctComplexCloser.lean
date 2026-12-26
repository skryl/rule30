import Rule30.SuccinctComplexEnd
import Rule30.ComplexityBellEnd

/-! A repetition-tree spelling of the entire first-report closer.
Only the number of copies of a fourteen-cell block grows unboundedly.
The first 20,668 or fewer cells depend on the padding phase. -/
namespace Rule30.Succinct.Complex.Report
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Rotor
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
set_option Elab.async false

def head (n : Nat) := List.ofFn fun i : Fin (Bell.room n+4) => Bell.close n i.val
def band := List.ofFn fun i : Fin 14 => Cap.level 2 (4+i.val)
def extra := List.ofFn fun i : Fin 3 => Cap.level 2 (4+i.val)
def copies (n : Nat) := 5821+12*Program.cap n
def trail (n : Nat) := Word.join (.copies (copies n) (.lit band)) (.lit (extra++[true]))
def ending (n : Nat) := Word.join (.lit (head n)) (trail n)

theorem size (n : Nat) :
    Bell.start n+(Bell.room n+4)+copies n*14+3=Program.size n := by
  unfold Bell.start Bell.room copies Program.size Program.wall Terminal.extent
  omega

theorem strip (n : Nat) : (trail n).width=copies n*14+4 := by
  simp only [trail,Word.width,List.length_append,band,extra,List.length_ofFn,
    List.length_singleton]

theorem span (n : Nat) : Bell.start n+(ending n).width=Program.size n+1 := by
  rw [ending,Word.width,Word.width,head,List.length_ofFn,strip]
  have := size n
  omega

theorem stripe (n i : Nat) (h : i<copies n*14+4) :
    (trail n).lookup i=some (if i=copies n*14+3 then true else Cap.level 2 (4+i)) := by
  rw [trail,Word.lookup,Word.width,Word.width,show band.length=14 from List.length_ofFn]
  split
  next e =>
    rw [Word.lookup,Word.width,show band.length=14 from List.length_ofFn,if_pos e,Word.lookup,
      band,List.getElem?_ofFn,dif_pos (by omega),if_neg (by omega),Cap.level,Cap.level,
      show (4+i%14)%14=(4+i)%14 by omega]
  rw [Word.lookup]
  by_cases a : i=copies n*14+3
  · rw [if_pos a,List.getElem?_append_right (by rw [show extra.length=3 from List.length_ofFn];omega),
      show extra.length=3 from List.length_ofFn,show i-copies n*14-3=0 by omega]
    rfl
  rw [if_neg a,List.getElem?_append_left (by rw [show extra.length=3 from List.length_ofFn];omega),
    extra,List.getElem?_ofFn,dif_pos (by omega),Cap.level,Cap.level,
    show (4+(i-copies n*14))%14=(4+i)%14 by omega]

theorem printed (n i : Nat) (h : i<(ending n).width) :
    (ending n).expand[i]?=
      some (if Bell.start n+i=Program.size n then true else Bell.close n i) := by
  have s := size n
  have u := span n
  rw [←Word.exact_lookup,ending,Word.lookup,Word.width,
    show (head n).length=Bell.room n+4 from List.length_ofFn]
  split
  next e =>
    rw [Word.lookup,head,List.getElem?_ofFn,dif_pos e,if_neg (by omega)]
  have d : Bell.room n+4≤20668 := Bell.small n
  rw [stripe _ _ (by omega)]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega),Bell.close,if_neg (by omega),Cap.level,Cap.level,
    show (4+(i-(Bell.room n+4)))%14=(i%67102+67102-Bell.room n)%14 by omega]

theorem cost (n : Nat) : (ending n).code.length≤62100+2*(copies n).log2 := by
  have a := Charge.Check.Compact.names (head n)
  have b := Charge.Check.Compact.names band
  have c := Charge.Check.Compact.names (extra++[true])
  have d := Bell.small n
  rw [show (head n).length=Bell.room n+4 from List.length_ofFn] at a
  rw [show band.length=14 from List.length_ofFn] at b
  rw [List.length_append,show extra.length=3 from List.length_ofFn,List.length_singleton] at c
  rw [ending,Nor.joinCost,trail,Nor.joinCost,Nor.copiesCost]
  omega

end Rule30.Succinct.Complex.Report
