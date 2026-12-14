import Rule30.WatchHeadSlotsDecode

/-!
An ordinary 46-tick block complements one of two adjacent scratch
records, keeping the other. The equations here allow *all* settings
of the flag, the records and the receiver. Only higher rays are fixed.
-/
namespace Rule30.HeadSlots
open Packet (Has agree evolve)
open Plan.Packed (join)
open Quad.Hidden (code bank)
open Quad.Glider (after)
open HeadEquity (marks)
open Ruler (frame)

def ready (x : Row) :=
  (∀ i,28≤i → i<33 → x i=false) ∧ Has x 33 92 (code true >>> 33)

def bits (z a b c : Bool) : Nat := 8*z.toNat+4*b.toNat+2*a.toNat+c.toNat

structure Block (x y : Row) : Prop where
  flag : y 27=(!x 27)
  left : y 25=(x 25 ^^ x 27)
  right : y 26=(x 26 ^^ (!x 27))
  reply : y 24=(x 24 ^^ x 26 ^^ (x 25 && !x 27))
  clear : ∀ i,28≤i → i<33 → y i=false

variable {x : Row} {r n : Nat} {s : State}

private theorem pattern (x : Row) (h : ∀ i,28≤i → i<33 → x i=false) :
    Has x 24 9 (bits (x 27) (x 25) (x 26) (x 24)) := by
  have g : ∀ z a q c : Bool, ∀ k : Fin 9,
      (bits z a q c).testBit k.val=
        (if k.val=0 then c else if k.val=1 then a else if k.val=2 then q
         else if k.val=3 then z else false) := by decide +kernel
  intro k hk
  rw [g _ _ _ _ ⟨k,hk⟩]
  simp only
  split
  · congr 1;omega
  split
  · congr 1;omega
  split
  · congr 1;omega
  split
  · congr 1;omega
  exact (h _ (by omega) (by omega)).symm

theorem block (h : ready x) : Block x (frame x 46) := by
  have g : ∀ z a b c : Bool,
      agree 9 (evolve (join 1 9 (bits z a b c) (code true >>> 33)) 46)
        (bits (!z) (a ^^ z) (b ^^ (!z)) (c ^^ b ^^ (a && !z)))=true := by
    decide +kernel
  have a := (after ((pattern x h.1).append h.2) 46 (m:=9) (by decide)).replace
    (Nat.le_refl _) (g _ _ _ _)
  have b : ∀ z u v c : Bool,
      (bits z u v c).testBit 0=c ∧ (bits z u v c).testBit 1=u ∧
      (bits z u v c).testBit 2=v ∧ (bits z u v c).testBit 3=z ∧
      ∀ k : Fin 5, (bits z u v c).testBit (4+k.val)=false := by decide +kernel
  obtain ⟨d,e,f,k,l⟩ := b (!x 27) (x 25 ^^ x 27) (x 26 ^^ (!x 27))
    (x 24 ^^ x 26 ^^ (x 25 && !x 27))
  refine ⟨(a 3 (by decide)).symm.trans k,(a 1 (by decide)).symm.trans e,
    (a 2 (by decide)).symm.trans f,(a 0 (by decide)).symm.trans d,?_⟩
  intro i hi u
  have p := l ⟨(i-28).toNat,by omega⟩
  rw [a _ (by dsimp;omega),show 24+↑(4+(i-28).toNat:Nat)=i by omega] at p
  exact p

theorem panel (n t : Nat) :
    ready ((train n).phase t) ∧
      (((train n).phase t 25 ^^ (train n).phase t 26)=(train n).phase t 27) := by
  have highPart (i : Nat) : Has ((train n).phase i) 33 92 (code true >>> 33) := by
    intro j hj
    rw [(train n).reset _ _ (by change (33:Int)≤33+↑j;omega)]
    change _=base n _
    rw [high n _ (by omega),bank,
      show ((33:Int)+↑j)/372=0 by omega,show marks n 0=true by simp [marks],
      show (((33:Int)+↑j)%372).toNat=33+j by omega,Nat.testBit_shiftRight]
  induction t with
  | zero =>
    refine ⟨⟨?_,highPart 0⟩,?_⟩
    · intro i _ hi
      rw [HeadContact.Train.zero]
      exact (train n).start.2 i hi
    rw [HeadContact.Train.zero]
    rfl
  | succ t ih =>
    have u := block ih.1
    have e : (train n).phase (t+1)=frame ((train n).phase t) 46 := by
      rw [HeadContact.Train.phase_add,Nat.mul_one];rfl
    refine ⟨⟨by rw [e];exact u.clear,highPart _⟩,?_⟩
    rw [e,u.left,u.right,u.flag,←ih.2]
    cases (train n).phase t 25 <;> cases (train n).phase t 26 <;> decide

theorem Engine.panel (h : Engine x r n s) :
    ready (HeadRates.shift x r) ∧
      (HeadRates.shift x r 25 ^^ HeadRates.shift x r 26)=HeadRates.shift x r 27 := by
  rw [h.exactRow]
  exact HeadSlots.panel _ _

end Rule30.HeadSlots
