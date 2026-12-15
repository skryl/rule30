import Rule30.CenterMasks
import Rule30.CompassQueueSpliceRun

/-! A period-143 left exterior with time period eleven. A finite
set of possible prefixes tracks a stationary boundary or a front
moving left. Every transition checks both higher extensions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Center (driven word_bit)
open Center.Reverse (word short crop)
open Center.Masks (word_next)

def pattern : Nat := 0x85ade5a420fa313a3bdf23c1cdcca43cbe7
def bit (i : Int) := pattern.testBit (i%143).toNat

theorem same {i j : Int} (h : i%143=j%143) : bit i=bit j := by
  rw [bit,bit,h]

private theorem table : ∀ i : Fin 143,
    localRule (bit (i.val-1)) (bit i.val) (bit (i.val+1))=bit (i.val+39) := by
  decide +kernel

theorem tick (i : Int) :
    localRule (bit (i-1)) (bit i) (bit (i+1))=bit (i+39) := by
  let j : Fin 143 := ⟨(i%143).toNat,by omega⟩
  have h : (j.val:Int)=i%143 := by unfold j;simp;omega
  rw [same (j:=j.val-1) (by omega),same (i:=i) (j:=j.val) (by omega),
    same (i:=i+1) (j:=j.val+1) (by omega),same (i:=i+39) (j:=j.val+39) (by omega)]
  exact table j

def Base (x : Row) (a p : Int) := ∀ i<a,x i=bit (p+(i-a))

def Band (x : Row) (a p : Int) (n S : Nat) :=
  Base x a p ∧ S.testBit (word x a n)=true

def back (d : Bool) : Int := if d then 1 else 0

def pass (n : Nat) (p : Int) (d : Bool) (v : Nat) :=
  let c := bit (p-1)
  let u := if d then driven (c.toNat+2*(v%2^n)) (bit (p-2)) else driven v c
  u%2^n

abbrev Valid (p : Int) (d : Bool) (n S T : Nat) :=
  ∀ v : Fin (2^(n+1)), S.testBit (v.val%2^n)=true →
    (d=true ∨ bit (p-1)=true ∨ v.val.testBit 0=bit p) ∧
      T.testBit (pass n p d v.val)=true

variable {x : Row} {a p r : Int} {n S T : Nat}

theorem Base.phase (h : Base x a p) (e : p%143=r%143) : Base x a r := by
  intro i hi
  rw [h i hi]
  exact same (by omega)

theorem Band.phase (h : Band x a p n S) (e : p%143=r%143) : Band x a r n S :=
  ⟨h.1.phase e,h.2⟩

theorem Base.next (h : Base x a p) {d : Bool}
    (e : d=true ∨ bit (p-1)=true ∨ x a=bit p) :
    Base (Rule30.step x) (a-back d) (p+39-back d) := by
  intro i hi
  have hd : 0≤back d := by cases d <;> decide
  have u := tick (p+(i-a))
  rw [Rule30.step,h _ (by omega),h _ (by omega),
    show p+(i-1-a)=p+(i-a)-1 by omega,
    show p+39-back d+(i-(a-back d))=p+(i-a)+39 by omega,←u]
  by_cases z : i+1<a
  · rw [h _ z,show p+(i+1-a)=p+(i-a)+1 by omega]
  have v : i=a-1 := by omega
  rw [v,Int.sub_add_cancel,show p+(a-1-a)=p-1 by omega,Int.sub_add_cancel]
  rcases e with k|k|k
  · rw [k,back] at hi
    simp only [if_true] at hi
    omega
  · rw [localRule,localRule,k,Bool.true_or,Bool.true_or]
  rw [k]

theorem Band.next (h : Band x a p n S) {d : Bool} (e : Valid p d n S T) :
    Band (Rule30.step x) (a-back d) (p+39-back d) n T := by
  have u := e ⟨word x a (n+1),short ..⟩ (by rw [crop];exact h.2)
  dsimp only at u
  constructor
  · apply h.1.next
    rw [word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero] at u
    exact u.1
  have c : x (a-1)=bit (p-1) := by rw [h.1 _ (by omega),show p+(a-1-a)=p-1 by omega]
  have b : x (a-2)=bit (p-2) := by rw [h.1 _ (by omega),show p+(a-2-a)=p-2 by omega]
  have z := u.2
  cases d
  · have m := word_next x (a-1) n
    rw [Int.sub_add_cancel,c] at m
    rw [back,if_neg (by decide),Int.sub_zero,m]
    exact z
  have m := word_next x (a-2) n
  rw [show a-2+1=a-1 by omega,word,b,c,Int.sub_add_cancel] at m
  rw [back,if_pos rfl,m]
  rw [pass,if_pos rfl,crop] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
