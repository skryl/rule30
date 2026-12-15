import Rule30.HiddenTileAcornWall
import Rule30.CenterGap

/-! Lift the ten-bit calculation to all continuations of a physical row.
Only site 10 can supply a new bit on each step. -/
namespace Rule30.HiddenTile.Acorn
open Center (word_bit driven driven_bit)
open Center.Reverse (word short crop)

def detector : Detector := ⟨-1,[false,true,true,true],by decide⟩

theorem mark {x : Row} : detector.fires x ↔
    x (-1)=false ∧ x 0=true ∧ x 1=true ∧ x 2=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,l⟩
  change i<4 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | n+4 => omega

def Reads (x : Row) (w z : Nat) := ∀ i : Nat, i<w → x i=z.testBit i

theorem Reads.next {x : Row} {w z : Nat} (h : Reads x (w+1) z) :
    Reads (step x) w (packed (x (-1)) z) := by
  intro i l
  rw [packed,Nat.shiftRight_eq_div_pow,show (2:Nat)^1=2 by decide]
  change step x i=(driven z (x (-1))).testBit i
  rw [step,driven_bit,h _ (by omega),show (↑i:Int)+1=↑(i+1) by omega,h _ (by omega)]
  by_cases a : i=0
  · rw [if_pos a,a];rfl
  rw [if_neg a,show (↑i:Int)-1=↑(i-1) by omega,h _ (by omega)]

theorem Reads.value {x : Row} {w z : Nat} (h : Reads x w z) :
    word x 0 w=z%2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases a : i<w
  · rw [decide_eq_true a,Bool.true_and,word_bit _ _ a,Int.zero_add,h _ a]
  rw [decide_eq_false a,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem extend (x : Row) :
    ∃ b : Bool, Reads x 11 (word x 0 10+1024*b.toNat) := by
  let n := word x 0 11
  have v : n<2048 := short ..
  have b : n%1024=word x 0 10 := crop ..
  obtain ⟨u,h⟩ : ∃ u : Bool, n=word x 0 10+1024*u.toNat := by
    by_cases q : n<1024
    · exact ⟨false,by simp;omega⟩
    exact ⟨true,by simp;omega⟩
  refine ⟨u,?_⟩
  intro i hi
  rw [←h,show n=word x 0 11 by rfl,word_bit _ _ hi,Int.zero_add]

def State (x : Row) (p : Nat) (e : Bool) :=
  West x p ∧ inside p e (word x 0 10)=true

variable {x : Row} {p : Nat} {e : Bool}

theorem State.read (h : State x p e) (l : p<22) :
    (clock p || x 0)=(clock p || shield p) ∧
    (p=0 → x 1=e) ∧
    (detector.fires x ↔ p=20 ∧ e=false ∧ x 3=false) ∧
    ∀ b : Bool, inside ((p+1)%22) (remember p e (word x 0 10))
      (advance p (word x 0 10) b)=true := by
  have c := closed ⟨p,l⟩ e ⟨word x 0 10,short ..⟩ h.2
  dsimp only at c
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),word_bit _ _ (by decide)] at c
  rw [mark,h.1.pin]
  exact c

theorem State.next (h : State x p e) (l : p<22) :
    State (step x) ((p+1)%22) (if p=20 then update e (x 3) else e) := by
  obtain ⟨a,_,_,c⟩ := h.read l
  obtain ⟨b,v⟩ := extend x
  refine ⟨h.1.next l a,?_⟩
  have z := c b
  rw [v.next.value,h.1.pin]
  rw [remember,word_bit _ _ (by decide)] at z
  exact z

theorem State.pin (h : State x 0 e) : x 1=e := (h.read (by decide)).2.1 rfl

theorem State.hit (h : State x p e) (l : p<22) :
    detector.fires x ↔ p=20 ∧ e=false ∧ x 3=false := (h.read l).2.2.1

end Rule30.HiddenTile.Acorn
