import Rule30.WatchHeadRates

/-!
A 23-tick block uses only the first 46 rays of the high bank.
Those rays agree across both forms of a record. Iterating 32 times
returns the entire arbitrary tape and executes one instruction.
-/
namespace Rule30.HeadRates
open Packet (Has)
open Quad.Hidden (bank code block quiet move)
open Ruler (frame)

structure Rail (v m : Row) (w : Nat) : Prop where
  group : Has v (-26) 26 w
  high : ∀ i≥0, v i=bank m i

abbrev Port (v m : Row) (b : Bits) := Rail v m b.word

variable {v m : Row} {w : Nat} {b : Bits}

theorem Rail.shift (h : Rail v m w) :
    Rail (frame v 23) (fun i => !m i) (brief w) := by
  have a : Has v (-26+↑(26:Nat)) 46 (code false) := by
    have p := (block m 0).replace (m:=46) (by decide) (quiet (m 0) false)
    intro i hi
    rw [p i hi,h.high _ (by omega),show (-26:Int)+↑(26:Nat)=372*0 by omega]
  have z := (h.group.append a).after 23 (m:=26) (by decide)
  constructor
  · intro i hi
    rw [brief,Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,
      z i hi,frame,show (-26:Int)+↑(23:Nat)+↑i= -26+↑i+↑(23:Nat) by omega]
  intro i hi
  rw [Ruler.same h.high 23 i hi,move]

theorem Rail.more (h : Rail v m w) (n : Nat) :
    Rail (frame v (46*n)) m (loop w (2*n)) := by
  induction n with
  | zero => simpa [Ruler.origin,loop] using h
  | succ n ih =>
    rw [Nat.mul_succ,show 46*n+46=46*n+23+23 by omega,Ruler.add,Ruler.add]
    simpa [Nat.mul_succ,loop] using ih.shift.shift

theorem command (h : Port v m b) : Port (frame v 736) m b.next := by
  have a := h.more 16
  rw [show 2*16=32 by decide,result] at a
  exact a

def raw (v : Row) (j : Int) : Bits :=
  ⟨v (j-26),v (j-25),v (j-24),v (j-23),v (j-22)⟩

theorem read (h : Port v m b) : raw v 0=b := by
  have u : ∀ x y q r s : Bool, let a := (Bits.mk x y q r s).word
      a.testBit 0=x ∧ a.testBit 1=y ∧ a.testBit 2=q ∧
      a.testBit 3=r ∧ a.testBit 4=s := by decide +kernel
  obtain ⟨a,d,e,f,g⟩ := u b.x b.y b.q b.r b.s
  have l := h.group
  change Bits.mk (v (-26+↑(0:Nat))) (v (-26+↑(1:Nat))) (v (-26+↑(2:Nat)))
    (v (-26+↑(3:Nat))) (v (-26+↑(4:Nat)))=b
  rw [←l 0 (by decide),←l 1 (by decide),←l 2 (by decide),←l 3 (by decide),
    ←l 4 (by decide),a,d,e,f,g]

end Rule30.HeadRates
