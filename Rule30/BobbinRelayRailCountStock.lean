import Rule30.BobbinRelayRailCountRise

/-!
Both count identities hold for the same literal period-14 stream.
The choice of which identity to read belongs to the observation
schedule. No command selection mechanism is assumed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

def wave (w : Nat) : Tape := fun i => w.testBit (i%14)
def stock := wave 0xc3d
def early := wave 0x3d3

theorem repeating (w : Nat) : Repeats (wave w) 0 14 := by
  intro i _;simp [wave]

theorem fillRepeats {x : Tape} {b p : Nat} (h : Repeats x b p) (q : Carry) :
    Repeats (fill q x) (b+2) p := by
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
  rw [Nat.add_comm 2 j,show j+2+p=j+p+2 by omega,fill,fill,show j+p+2=j+2+p by omega]
  exact h.push _ (by omega)

theorem filled {x : Tape} {b p : Nat} (h : Repeats x b p) (t : Trace) :
    Repeats (fillTrace t x) (b+2*t.length) p := by
  induction t with
  | nil => simpa [fillTrace] using h
  | cons a t ih =>
    rw [List.length_cons,show b+2*(t.length+1)=b+2*t.length+2 by omega]
    exact fillRepeats ih a

theorem joinRepeats {x : Tape} {b p : Nat} (h : Repeats x b p) (w : Tape) (n : Nat) :
    Repeats (Rec.concat w n x) (n+b) p := by
  intro i hi
  rw [Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),
    show i+p-n=i-n+p by omega,h _ (by omega)]

theorem agree {x y : Tape} {b : Nat} (h : Repeats x b 14) (g : Repeats y 0 14)
    (t : ∀ i : Fin (b+14),x i.val=y i.val) : x=y := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<b+14
    · exact t ⟨i,l⟩
    rw [show i=i-14+14 by omega,h _ (by omega),g _ (by omega),ih _ (by omega)]

theorem first : push early=stock := by
  apply agree (repeating 0x3d3).push (repeating 0xc3d)
  decide +kernel

theorem grows : up stock=stock := by
  apply agree (filled (joinRepeats (repeating 0xc3d) plate 36) pair) (repeating 0xc3d)
  decide +kernel

theorem falls : down stock=stock := by
  apply agree (filled (repeating 0xc3d) pulse) (repeating 0xc3d)
  decide +kernel

variable {x : Tape} {n k : Nat}

theorem increaseStock (h : Ready x n k stock) :
    Ready (passes x 2) (n+36) (k+1) stock :=
  increase (by rwa [grows])

theorem decreaseStock (h : Ready x n (k+1) stock) :
    Ready (passes x 7) n k stock :=
  decrease (by rwa [falls])

theorem rise (h : Ready x n k stock) (a : Nat) :
    Ready (passes x (2*a)) (n+36*a) (k+a) stock := by
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [show 2*(a+1)=2*a+2 by omega,passes_add,show n+36*(a+1)=n+36*a+36 by omega]
    exact increaseStock ih

theorem fall (h : Ready x n k stock) (a : Nat) (l : a≤k) :
    Ready (passes x (7*a)) n (k-a) stock := by
  induction a with
  | zero => exact h
  | succ a ih =>
    have e := ih (by omega)
    rw [show k-a=k-(a+1)+1 by omega] at e
    rw [show 7*(a+1)=7*a+7 by omega,passes_add]
    exact decreaseStock e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
