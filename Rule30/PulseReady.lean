import Rule30.PulseSupply

/-!
One raw state bit and the seam between that bit and the next
instruction. The next instruction supplies a payload for OR
or inverts the signal.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler

def lag (x : Bool) : Nat := if x then 0 else 19

def Face (x : Bool) (y : Row) :=
  (∀ j : Int, -2457≤j → j< (-2419:Int)+↑(lag x) → y j=packedRow 0 approachWord (j-↑(lag x))) ∧
  Guard entry y (-2419+↑(lag x))

def Active (p : Program) (i : Nat) (x : Bool) (y : Row) :=
  Face x y ∧ ∀ j, j< -2457 → y j=material p i (address j)

def Input (c : Code) (x : Bool) (w : Nat) :=
  LowEq (w >>> 1302) (ticket c >>> 1302) (width c) ∧
  LowEq (w >>> (2293+extra c)) (approachWord >>> (2293-lag x)) (38+lag x)

instance (c : Code) (x : Bool) (w : Nat) : Decidable (Input c x w) := by unfold Input;infer_instance

variable {p : Program} {i w : Nat} {y : Row} {x z : Bool} {c : Code}

theorem lag_bound (x : Bool) : lag x≤19 := by cases x <;> decide

theorem Active.load (a : Active p i x y) (e : p i=c) (test : Input c x w) :
    Mark entry 0 w (2331+extra c+lag x) (shift y (-↑(extra c))) := by
  have b := lag_bound x
  constructor
  · intro j lo hi
    rw [shift]
    by_cases z : j<2293+extra c
    · have h := test.1.read (j-1302) (by unfold width;omega)
      rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 1302+(j-1302)=j by omega] at h
      rw [a.2 _ (by omega),
        show address (-4750-↑(0:Nat)+j+ -↑(extra c))=2292+extra c-j by unfold address;omega,
        material,e,dif_pos (by unfold width;omega),
        show 2292+extra c-(2292+extra c-j)=j by omega,h]
    have h := test.2.read (j-(2293+extra c)) (by omega)
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 2293+extra c+(j-(2293+extra c))=j by omega] at h
    rw [a.1.1 _ (by omega) (by omega),packedRow,h]
    apply congrArg (fun z => approachWord.testBit z);omega
  obtain ⟨n,le,f⟩ := a.1.2
  refine ⟨n,le,fun j hj => ?_⟩
  rw [shift,
    show -4750-(↑(0:Nat):Int)+↑(2331+extra c+lag x:Nat)+j+ -↑(extra c)= -2419+↑(lag x)+j by omega,
    f _ hj]

def Return (c : Code) (z : Bool) (y : Row) :=
  Mark entry (991-lag z) approachWord 2331 (frame (shift y (-↑(extra c))) (ticks c)) ∧
  SharedAs (ref c) (shift y (-↑(extra c))) 0 (ticks c)

theorem Active.next (a : Active p i x y) (r : Return (p i) z y) :
    Active p (i+1) z (shift (frame y (ticks (p i))) (-↑(width (p i)))) := by
  have b := lag_bound z
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j lo hi
    rw [shift,packedRow]
    have e := r.1.1 (j-↑(lag z)+4750+↑(0:Nat)).toNat (by omega) (by omega)
    rw [move,shift,
        show (-4750:Int)-↑(991-lag z:Nat)+↑(j-↑(lag z)+4750+↑(0:Nat)).toNat+
          -↑(extra (p i))=j+ -↑(width (p i)) by unfold width;omega] at e
    exact e
  · obtain ⟨l,u,v⟩ := r.1.2
    refine ⟨l,u,fun k hk => ?_⟩
    have g := v k hk
    rw [move,shift] at g
    rw [shift,
      show (-2419:Int)+↑(lag z)+k+ -↑(width (p i))=
        -4750-↑(991-lag z:Nat)+↑(2331:Nat)+k+ -↑(extra (p i)) by unfold width;omega,g]
  intro j lo
  rw [shift,preloaded (p:=p) (i:=i) (fun k l => a.2 _ (by omega)) r.2 (by unfold width;omega),
      show j+ -↑(width (p i))+↑(width (p i))=j by omega]

def initRow (p : Program) (x : Bool) : Row := fun j =>
  if j< -2457 then material p 0 (address j) else packedRow 0 approachWord (j-↑(lag x))

theorem initial (p : Program) (x : Bool) : Active p 0 x (initRow p x) := by
  refine ⟨⟨fun j l _ => if_neg (by omega),?_⟩,fun j l => if_pos l⟩
  have e : Present entry approachWord 2331 78 := by decide +kernel
  refine ⟨78,e.1,fun k hk => ?_⟩
  rw [initRow,if_neg (by omega),← e.2,Nat.testBit_and,
    show mask entry.width=Rule30.Plan.Packed.ones _ by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hk,Bool.and_true,Nat.testBit_shiftRight,
    packedRow,show ((-2419:Int)+↑(lag x)+k-↑(lag x)+4750+↑(0:Nat)).toNat=2331+k by omega]

theorem Active.read (a : Active p i x y) :
    y (-2456)=x ∧ y (-2458)=(p i).getD true ∧ y (-2462)=(p i).isNone := by
  refine ⟨?_,?_,?_⟩
  · rw [a.1.1 _ (by omega) (by omega)]
    cases x <;> decide +kernel
  · rw [a.2 _ (by decide),show address (-2458)=0 by decide,material,dif_pos (by unfold width;omega)]
    cases p i with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  rw [a.2 _ (by decide),show address (-2462)=4 by decide,material,dif_pos (by unfold width;omega)]
  cases p i with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

end Rule30.Rotor.Front.Pulse
