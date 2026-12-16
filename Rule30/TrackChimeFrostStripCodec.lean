import Rule30.TrackChimeFrostStripStream

/-! Nine literal bits per command. The first two ones of each
32-site block are the only adjacent high pair in that block. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def encode (d : Op) := d.1.val*81+d.2.val

def decode (n : Nat) : Op :=
  (⟨n/81%4,by omega⟩,⟨n%81,by omega⟩)

theorem inverse (d : Op) : decode (encode d)=d := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [encode,decode] <;> omega

def read : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | n+1,b => (b 0).toNat+2*read n (fun i => b (i+1))

theorem scan (n v : Nat) (b : Nat → Bool) (l : v<2^n)
    (g : ∀i,i<n → b i=v.testBit i) : read n b=v := by
  induction n generalizing v b with
  | zero => rw [read,Nat.eq_zero_of_le_zero (show v≤0 by omega)]
  | succ n ih =>
    rw [Nat.pow_succ] at l
    rw [read,g _ (by omega),Nat.testBit_zero,
      ih (v/2) _ (by omega) (fun i h => by rw [g _ (by omega),Nat.testBit_succ])]
    by_cases a : v%2=1
    · rw [decide_eq_true a];simp [Bool.toNat];omega
    rw [decide_eq_false a];simp [Bool.toNat];omega

def here (x : Row) (i : Int) := x (i-17) && x (i-16)
def get (x : Row) (i : Int) := decode (read 9 (fun j => x (i-14+2*↑j)))

variable (p : CTS.Program) (w : Word)

def raw (i : Int) : Bool :=
  let j := (i-15)%32
  let d := program p w (blocks p w-(i+17).toNat/32)
  decide (15≤i ∧ i<2*↑(span p w)+15) &&
    (decide (j=0 ∨ j=1) || (decide (3≤j ∧ j≤19 ∧ j%2=1) &&
      (encode d).testBit ((j-3).toNat/2)))

theorem widthPos : 0<span p w := by rw [size];exact Nat.two_pow_pos _

theorem marker (x : Int) :
    here (raw p w) x=true ↔ 0<x ∧ x≤2*↑(span p w) ∧ x%32=0 := by
  have m : span p w=16*blocks p w := rfl
  simp only [here,raw,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b|⟨b,_⟩⟩,⟨c,d|⟨d,_⟩⟩⟩ <;> omega
  intro a
  exact ⟨⟨by omega,.inl (by omega)⟩,⟨by omega,.inl (by omega)⟩⟩

def layout : Layout p (tape p w) where
  bits := raw p w
  first := by
    have h := widthPos p w
    constructor
    · simp [raw,show (15:Int)<2*↑(span p w)+15 by omega]
    intro i e
    simp [raw,show ¬(15:Int)≤i by omega]
  last := by
    intro i l
    have := floor p w
    simp [raw,show ¬i<2*↑(span p w)+15 by omega]

theorem command (x : Int) (l : here (raw p w) x=true) :
    get (raw p w) x=program p w (blocks p w-x.toNat/32) := by
  let d := program p w (blocks p w-x.toNat/32)
  have e := (marker p w x).mp l
  rw [get,scan _ (encode d) _ (by unfold encode;omega) ?_,inverse]
  intro j h
  let z := x-14+2*↑j
  have a : 15≤z ∧ z<2*↑(span p w)+15 := by unfold z;omega
  have b : (z-15)%32=3+2*↑j := by unfold z;omega
  have c : (z+17).toNat/32=x.toNat/32 := by unfold z;omega
  unfold z at a b c
  rw [raw]
  simp only [decide_eq_true a,Bool.true_and,b,c,
    decide_eq_false (show ¬(3+2*(j:Int)=0 ∨ 3+2*(j:Int)=1) by omega),
    decide_eq_true (show 3≤3+2*(j:Int) ∧ 3+2*(j:Int)≤19 ∧ (3+2*(j:Int))%2=1 by omega),
    Bool.false_or,show (3+2*(j:Int)-3).toNat/2=j by omega]
  rfl

end Rule30.TrackChime.Frost.Strip
