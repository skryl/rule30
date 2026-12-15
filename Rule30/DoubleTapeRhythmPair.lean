import Rule30.DoubleTapeRhythmFeedback

/-! Two source cells suffice to overwrite consecutive selector values
with 10. A four-cell helper word suffices for the inverse output,
including when a comparison is made on the same moving rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Ruler
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def Helper (x : Row) (a : Int) := Fits x (a+5) 4 9

def restore (x : Row) (a : Int) : Row := fun i =>
  if i=a+9 ∨ i=a+10 then true else x i

variable {x : Row} {a : Int}

theorem Helper.write (h : Helper x a) :
    frame x 4 (a+5)=(!data x a) := by
  let v := word x (a+9) 5
  let z := 9 ||| (v <<< 4)
  let y : Row := fun i => z.testBit (i-(a+5)).toNat
  have p : Packed y (a+5) z := by
    intro i
    unfold y
    rw [show (a+5+i-(a+5)).toNat=i by omega]
  have hi : Fits x (a+5+↑(4:Nat)) 5 v := by
    rw [show a+5+↑(4:Nat)=a+9 by omega]
    exact fun _ hi => (word_bit _ _ hi).symm
  have both : Fits x (a+5) 9 z := Fits.join h hi (by decide)
  have eq : frame x 4 (a+5)=frame y 4 (a+5) := by
    apply light_cone
    intro j lo top
    have u := (both (j-(a+5)).toNat (by omega)).trans (p (j-(a+5)).toNat).symm
    rwa [show a+5+↑(j-(a+5)).toNat=j by omega] at u
  have check (u : Fin 32) :
      (evolve (9 ||| (u.val <<< 4)) 4).testBit 0=(!selected u.val) := by
    decide +revert +kernel
  have q := p.after 4 0
  rw [Int.natCast_zero,Int.add_zero] at q
  rw [eq,q,←state.data]
  exact check ⟨_,state.small ..⟩

theorem Core.helper (h : Core x a) : Helper x a := by
  have table (i : Fin 4) : (302:Nat).testBit (5+i.val)=(9:Nat).testBit i.val := by
    decide +revert +kernel
  intro i hi
  rw [show a+5+i=a+↑(5+i:Nat) by omega,h.2 _ (by omega)]
  exact table ⟨i,hi⟩

theorem Core.frame (h : Core x a) (k : Nat) :
    Core (Ruler.frame x (11*k)) (a-11*k) := by
  have p := h.hold k
  constructor
  · intro j hj
    rw [Ruler.frame,p.1 _ (by omega),
      show 56+(j+↑(11*k:Nat)-a)=56+(j-(a-11*k)) by omega]
  intro i hi
  rw [Ruler.frame,show a-11*k+i+↑(11*k:Nat)=a+i by omega]
  exact p.2 i hi

theorem Core.raw (h : Core x a) (k : Nat) :
    data (Ruler.frame x (11*k)) (a-11*k)=signal x a k := by
  rw [(h.mux k).1,data,Ruler.frame,Ruler.frame,Ruler.frame,
    show a-11*k+9+↑(11*k:Nat)=a+9 by omega,
    show a-11*k+10+↑(11*k:Nat)=a+10 by omega,
    show a-11*k+11+↑(11*k:Nat)=a+11 by omega]

theorem clockShift (x : Row) (a : Int) (k r : Nat) :
    signal (frame x (11*k)) (a-11*k) r=signal x a (k+r) := by
  have same (y : Row) (t : Nat) (i : Int) : run y t i=frame y t (i-t) := by
    rw [frame,Int.sub_add_cancel]
  rw [signal,signal,same,same x,←add,Nat.mul_add,Nat.add_assoc,
    show a-11*k+8-↑(11*r+5:Nat)=a+8-↑(11*k+(11*r+5):Nat) by omega]

theorem Core.restore (h : Core x a) :
    let y := Rhythm.restore x a
    Core y a ∧ signal y a 0=true ∧ signal y a 1=false := by
  let y := Rhythm.restore x a
  have g : Core y a := h.copy (fun _ hi => if_neg (by omega))
  have b : y (a+9)=true ∧ y (a+10)=true := ⟨if_pos (.inl rfl),if_pos (.inr rfl)⟩
  have bits : (state y a).testBit 0=true ∧ (state y a).testBit 1=true := by
    rw [state,word_bit _ _ (by decide),word_bit _ _ (by decide),
      Int.natCast_zero,Int.add_zero,show a+9+↑(1:Nat)=a+10 by omega]
    exact b
  have table (u v : Fin 32) : u.val.testBit 0=true → u.val.testBit 1=true →
      (successors u.val).testBit v.val=true → selected v.val=false := by
    decide +revert +kernel
  refine ⟨g,?_,?_⟩
  · change run y 5 (a+8)=true
    rw [g.write.2.1,data,b.1,b.2]
    rfl
  rw [←g.input]
  exact table ⟨_,state.small ..⟩ ⟨_,state.small ..⟩ bits.1 bits.2 g.cycle.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
