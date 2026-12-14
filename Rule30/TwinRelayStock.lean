import Rule30.TwinRelayGate

/-!
All finite jobs share one left background and a blank right half.
After the finite list the same mechanism continues to invert the
accumulator at every return. The list and input select the phase.
-/
namespace Rule30.Twin.Loop
open RingScan

def flip : Item := ⟨fun x y => x ^^ y,true⟩

def play (w : List Item) : ListOfGates := fun i => (w[i]?).getD flip

def jobs (w : List Item) := compile (play w)

def blankScript : Script := fun _ => flip.encode

def background := input blankScript false

def build (w : List Item) (v : Bool) : Row := row (input (jobs w) v)

theorem after_list (w : List Item) (k : Nat) (h : w.length≤k) : play w k=flip := by
  rw [play,List.getElem?_eq_none h]
  rfl

theorem before_end (w : List Item) (k : Nat) (h : k<w.length) : play w k=w[k] := by
  rw [play,List.getElem?_eq_getElem h]
  rfl

theorem stock (w : List Item) (v : Bool) :
    ∀ i≥9+77*w.length,input (jobs w) v i=background i := by
  apply identical_later (q:=blankScript)
  intro k h
  rw [jobs,compile,after_list w _ h];rfl

theorem left_period :
    ∃ b r, 0<r ∧ b+r≤9+2^77 ∧ Repeats background b r := by
  obtain ⟨b,r,h,l,p⟩ := periodic blankScript 1 (by decide) rfl
  refine ⟨9+b,r,h,by rw [Nat.mul_one] at l;omega,?_⟩
  intro i hi
  rw [background,input,input,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),show i+r-9=i-9+r by omega,p _ (by omega)]

theorem fixed :
    ∃ b r,0<r ∧ (∀ i≥b,background (i+r)=background i) ∧
    ∀ (w : List Item) (v : Bool),
    (∀ i>0,build w v i=false) ∧
    ∀ i≥9+77*w.length,build w v (-(i:Int))=background i := by
  obtain ⟨b,r,h,_,p⟩ := left_period
  refine ⟨b,r,h,p,?_⟩
  intro w v
  refine ⟨blank _,?_⟩
  intro i hi
  rw [build,row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega,stock w v i hi]

theorem rolling (w : List Item) (v : Bool) (k : Nat) (h : w.length≤k) :
    view (jobs w) v (k+1) (address (k+1))=
      (!view (jobs w) v k (address k)) := by
  rw [command_bit,command_bit,eval,jobs,compile,Item.action,after_list _ _ h]
  simp [flip,compile]

theorem alternates (w : List Item) (v : Bool) (j : Nat) :
    let k := w.length+j
    view (jobs w) v k (address k)=
      (view (jobs w) v w.length (address w.length) ^^ decide (j%2=1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    dsimp only at *
    rw [← Nat.add_assoc,rolling _ _ _ (by omega),ih]
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
    · simp [h,show (j+1)%2=1 by omega]
    simp [h,show (j+1)%2=0 by omega]

end Rule30.Twin.Loop
