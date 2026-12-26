import Rule30.SuccinctSeed
import Rule30.SuccinctCode

/-! A fixed eventually periodic western control and an arbitrary
compact eastern word. Address zero is the start of the word. The
finite header and the two infinite backgrounds depend on the
controller alone. -/
namespace Rule30.Succinct
set_option Elab.async false
set_option maxHeartbeats 2000000

def between (f : Nat → Bool) (w : Word) : Row :=
  fun i => if i<0 then f (-1-i).toNat else w.bit i.toNat

structure Tail (f : Nat → Bool) where
  lead : Nat
  period : Nat
  pos : 0<period
  cycle : ∀i,lead≤i → f (i+period)=f i

namespace Tail
variable {f : Nat → Bool} (a : Tail f)

def west : Period :=
  ⟨List.ofFn (fun i : Fin a.period => f (a.lead+i.val)),by
    rw [List.length_ofFn];exact a.pos⟩

def header : Word :=
  .lit (List.ofFn (fun i : Fin a.lead => f (a.lead-1-i.val)))

def load (w : Word) : Seed := ⟨-↑a.lead,.join a.header w⟩

def machine : Loader where
  left := a.west
  right := blank
  compile xs := a.load ((Word.decode xs).getD (.lit []))

theorem width : a.header.width=a.lead := by simp [header,Word.width]

theorem header_bit (i : Nat) (h : i<a.lead) :
    a.header.bit i=f (a.lead-1-i) := by
  simp [header,Word.bit,Word.lookup,List.getElem?_ofFn,h]

theorem reduce (i : Nat) : f (a.lead+i%a.period)=f (a.lead+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<a.period
    · rw [Nat.mod_eq_of_lt h]
    have p := a.pos
    rw [Nat.mod_eq_sub_mod (by omega),ih _ (by omega),
        ←a.cycle (a.lead+(i-a.period)) (by omega),show a.lead+(i-a.period)+a.period=a.lead+i by omega]

theorem west_bit (i : Nat) : a.west.read i=f (a.lead+i) := by
  simpa [west,Period.read,List.get_eq_getElem] using a.reduce i

theorem initial (w : Word) : (a.load w).row a.west blank=between f w := by
  funext i
  by_cases l : i< -↑a.lead
  · rw [between,if_pos (by omega)]
    change Seed.row ⟨-↑a.lead,_⟩ _ _ _=_
    simp only [Seed.row,if_pos l]
    rw [a.west_bit,show a.lead+(-↑a.lead-i-1:Int).toNat=(-1-i).toNat by omega]
  let j := (i+↑a.lead).toNat
  have e : (a.load w).start+↑j=i := by simp only [load];unfold j;omega
  have t := (a.load w).tail a.west j
  rw [e] at t
  rw [t,between]
  change (Word.join a.header w).bit j=_
  rw [Word.bit,Word.lookup,a.width]
  by_cases h : i<0
  · have b : j<a.lead := by unfold j;omega
    rw [if_pos b,if_pos h]
    exact (a.header_bit j b).trans (congrArg f (by unfold j;omega))
  rw [if_neg (show ¬j<a.lead by unfold j;omega),if_neg h,
      show j-a.lead=i.toNat by unfold j;omega]
  rfl

theorem exact (w : Word) : a.machine.install w.code=between f w := by
  simp only [machine,Loader.install,Word.roundtrip,Option.getD_some]
  exact a.initial w

theorem runs (w : Word) (t : Nat) :
    Rule30.run (a.machine.explicit.row w.code) t=Rule30.run (between f w) t := by
  rw [←a.machine.equal,a.exact]

theorem budget (w : Word) :
    (a.load w).body.code.length=w.code.length+(a.lead+2*a.lead.log2+7) := by
  simp only [load,header,Word.code,List.length_cons,List.length_append,
    List.length_ofFn,number_length]
  omega

end Tail
end Rule30.Succinct
