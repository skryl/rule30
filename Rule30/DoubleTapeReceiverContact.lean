import Rule30.DoubleTapeReceiverRoute
import Rule30.FrontPass

/-! The recurrent detector now needs just one raw bit. Put a pure
background up to the contact, leaving every higher cell arbitrary.
Every low restores the same contract. A high generates the raw
pulse and its guard one sample later. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare Ruler
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def tap (d : Nat) := port d+7
def Contact (x : Row) (d : Nat) :=
  Base x (port d+6) 32 ∧
  (x (tap d)=false → x (port d+6)=false ∧ x (port d+8)=true ∧ x (port d+9)=true)

private def maskAt : Nat → Nat
  | 0 => 0x1000100010001000
  | 1 => 0x80008000800080
  | 2 => 0x202020000020200
  | 3 => 0x8800800088008000
  | 4 => 0x1010100010101
  | 5 => 0x2202200222000002
  | 6 => 0x8802808008028
  | 7 => 0x1011111110011110
  | 8 => 0x5141504011404040
  | 9 => 0x404248402042484
  | 10 => 0x4550455044104540
  | _ => 0x5848180818481808

private theorem transitions (t : Fin 11) :
    Queue.Flare.Valid (32+39*↑t.val) false 6 (maskAt t.val) (maskAt (t.val+1)) := by
  decide +revert +kernel

variable {x : Row} {d : Nat}

theorem contact (h : Base x (port d+10) 36) : Contact x d := by
  constructor
  · intro i hi
    rw [h _ (by omega),show 36+(i-(port d+10))=32+(i-(port d+6)) by omega]
  intro _
  rw [h _ (by omega),h _ (by omega),h _ (by omega),
    show 36+(port d+6-(port d+10))=32 by omega,
    show 36+(port d+8-(port d+10))=34 by omega,
    show 36+(port d+9-(port d+10))=35 by omega]
  decide

theorem Contact.reset (h : Contact x d) (off : x (tap d)=false) :
    Base x (port d+10) 36 := by
  intro i hi
  by_cases lo : i<port d+6
  · rw [h.1 _ lo,show 32+(i-(port d+6))=36+(i-(port d+10)) by omega]
  obtain ⟨a,b,c⟩ := h.2 off
  rcases (show i=port d+6 ∨ i=tap d ∨ i=port d+8 ∨ i=port d+9 by unfold tap;omega) with
    rfl|rfl|rfl|rfl
  · rw [a,show 36+(port d+6-(port d+10))=32 by omega];decide
  · rw [off,show 36+(tap d-(port d+10))=33 by unfold tap;omega];decide
  · rw [b,show 36+(port d+8-(port d+10))=34 by omega];decide
  rw [c,show 36+(port d+9-(port d+10))=35 by omega];decide

theorem Contact.lower (h : Contact x d) : Open x d ∧ x (port d)=false := by
  constructor
  · apply opened
    · intro i hi
      rw [h.1 _ (by omega),show 32+(i-(port d+6))=26+(i-port d) by omega]
    rw [h.1 _ (by omega),show 32+(port d+1-(port d+6))=27 by omega];decide
  rw [h.1 _ (by omega),show 32+(port d-(port d+6))=26 by omega];decide

private theorem pack (x : Row) (d : Nat) (t : Nat) :
    let w := word x (port d+6) t
    (∀ k<t, w.testBit k=x (port d+6+k)) := fun _ hi => word_bit _ _ hi

private theorem wait (h : Contact x d) (off : x (tap d)=false) (t : Nat) (hi : t≤11) :
    Band (run x t) (port d+6) (32+39*t) 6 (maskAt t) := by
  induction t with
  | zero =>
    have table (v : Fin 64) : v.val.testBit 0=false → v.val.testBit 1=false →
        v.val.testBit 2=true → v.val.testBit 3=true → (maskAt 0).testBit v.val=true := by
      decide +revert +kernel
    obtain ⟨a,b,c⟩ := h.2 off
    refine ⟨h.1,table ⟨word x (port d+6) 6,short ..⟩ ?_ ?_ ?_ ?_⟩
    · rw [pack _ _ _ _ (by decide),Int.natCast_zero,Int.add_zero,a]
    · rw [pack _ _ _ _ (by decide),show port d+6+↑(1:Nat)=tap d by unfold tap;omega,off]
    · rw [pack _ _ _ _ (by decide),show port d+6+↑(2:Nat)=port d+8 by omega,b]
    rw [pack _ _ _ _ (by decide),show port d+6+↑(3:Nat)=port d+9 by omega,c]
  | succ t ih =>
    have a := (ih (by omega)).next (transitions ⟨t,by omega⟩)
    rw [show back false=0 by rfl,Int.sub_zero,Int.sub_zero,
      show (32:Int)+39*t+39=32+39*↑(t+1:Nat) by omega] at a
    exact a

theorem Contact.again (h : Contact x d) (off : x (tap d)=false) :
    Contact (run x 11) d := by
  have a := wait h off 11 (by decide)
  have table (v : Fin 64) : (maskAt 11).testBit v.val=true → v.val.testBit 1=false →
      v.val.testBit 0=false ∧ v.val.testBit 2=true ∧ v.val.testBit 3=true := by
    decide +revert +kernel
  refine ⟨a.1.phase (by decide),?_⟩
  intro b
  have e := table ⟨word (run x 11) (port d+6) 6,short ..⟩ a.2
  dsimp only at e
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero,
    show port d+6+↑(1:Nat)=tap d by unfold tap;omega,
    show port d+6+↑(2:Nat)=port d+8 by omega,show port d+6+↑(3:Nat)=port d+9 by omega] at e
  exact e b

private theorem writes (v : Fin 256) :
    let w := evolve (414238 ||| (v.val <<< 19)) 11
    let f := v.val.testBit 0 || v.val.testBit 1
    w.testBit 2=f ∧ w.testBit 3=true ∧ w.testBit 4=f := by
  decide +revert +kernel

theorem pair (base : Base x (port d+6) 32) :
    let y := run x 11
    let f := x (port d+6) || x (tap d)
    y (port d)=f ∧ y (port d+1)=true ∧ y (port d+2)=f := by
  let j := port d-13
  let v := word x (port d+6) 8
  have low : Fits x j 19 414238 := by
    have table (k : Fin 19) : Queue.Flare.bit (13+k.val)=(414238:Nat).testBit k.val := by
      decide +revert +kernel
    intro i hi
    rw [base _ (by unfold j;omega),show 32+(j+i-(port d+6))=13+i by unfold j;omega]
    exact table ⟨i,hi⟩
  have top : Fits x (j+↑(19:Nat)) 8 v := by
    intro i hi
    rw [show j+↑(19:Nat)=port d+6 by unfold j;omega]
    exact (pack x d 8 i hi).symm
  let w := 414238 ||| (v <<< 19)
  have input : Fits x j 27 w := low.join top (by decide)
  let z : Row := fun i => w.testBit (i-j).toNat
  have p : Packed z j w := by
    intro k
    unfold z
    rw [show (j+k-j).toNat=k by omega]
  have output (i : Nat) (hi : i<5) : run x 11 (j+i+11)=(evolve w 11).testBit i := by
    rw [←p.after]
    change frame x 11 (j+i)=_
    apply light_cone
    intro k lo high
    have a := (input (k-j).toNat (by omega)).trans (p (k-j).toNat).symm
    rwa [show j+↑(k-j).toNat=k by omega] at a
  have f := writes ⟨word x (port d+6) 8,short ..⟩
  dsimp only at f ⊢
  rw [pack x d 8 0 (by decide),pack x d 8 1 (by decide),
    Int.natCast_zero,Int.add_zero,show port d+6+↑(1:Nat)=tap d by unfold tap;omega] at f
  rw [show port d+2=j+↑(4:Nat)+11 by unfold j;omega,
    show port d+1=j+↑(3:Nat)+11 by unfold j;omega,
    show run x 11 (port d)=run x 11 (j+↑(2:Nat)+11) by rw [show j+↑(2:Nat)+11=port d by unfold j;omega],
    output 2 (by decide),output 3 (by decide),output 4 (by decide)]
  exact f

theorem Contact.write (h : Contact x d) :
    let y := run x 11
    y (port d)=x (tap d) ∧ y (port d+1)=true ∧ y (port d+2)=x (tap d) := by
  have e := pair h.1
  have f : (x (port d+6) || x (tap d))=x (tap d) := by
    cases v : x (tap d) with
    | false => rw [(h.2 v).1];rfl
    | true => rw [Bool.or_true]
  dsimp only at e
  rwa [f] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
