import Rule30.CounterBranchTransfer

/-!
A period-36 western field, finite patch, blank eastern tail.
The checks use a whole packed row for each of a few ticks.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake
open Plan.Packed (pack pack_bit ones ones_bit)

def west (j : Int) := (0x65716a7a3 : Nat).testBit (j%36).toNat
def row (w : Nat) (j : Int) := if j<0 then west j else w.testBit j.toNat

theorem period (t : Nat) (i j : Int) (e : i%36=j%36) :
    ray west t i=ray west t j := by
  induction t generalizing i j with
  | zero => simp [start,west,e]
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance]
    congr 1 <;> apply ih <;> omega

theorem cycle : ray west 3=west := by
  have table (i : Fin 36) : ray west 3 i.val=west i.val := by decide +revert +kernel
  funext j
  let i : Fin 36 := ⟨(j%36).toNat,by omega⟩
  have e : j%36=i.val%36 := by change j%36=(↑(j%36).toNat:Int)%36;omega
  rw [period 3 j _ e,table]
  unfold west
  rw [e]

theorem below (w : Nat) : Closed (row w) 3 (-1) := by
  have h : Agree (-1) (row w) west := fun i l => if_pos (by omega)
  intro k l
  rw [h.after 3 _ l,h k l,cycle]

def patch (w t : Nat) :=
  (w <<< (2*t)) ||| pack (fun i => west (i-↑(2*t:Nat))) (2*t)

theorem patch_bit (w t i : Nat) :
    (patch w t).testBit i=row w (i-↑(2*t:Nat)) := by
  rw [patch,Nat.testBit_or,Nat.testBit_shiftLeft,pack_bit,row]
  split
  · simp [show i<2*t by omega,show ¬ 2*t≤i by omega]
  simp [show 2*t≤i by omega,show ¬ i<2*t by omega,
    show ((i:Int)-2*↑t).toNat=i-2*t by omega]

def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => evolve (w ^^^ ((w >>> 1) ||| (w >>> 2))) t

theorem evolution (x : Row) (w t : Nat) (h : ∀ i : Nat, w.testBit i=x (i-↑(2*t:Nat)))
    (i : Nat) : (evolve w t).testBit i=ray x t i := by
  induction t generalizing w x with
  | zero => simpa [evolve,start] using h i
  | succ t ih =>
    rw [evolve,Nat.add_comm t 1,Carrier.add]
    apply ih
    intro k
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      h,h,h,Carrier.advance,start,localRule]
    rw [show (k:Int)-↑(2*(t+1):Nat)=k-↑(2*t:Nat)-2 by omega,
      show (↑(1+k:Nat):Int)-↑(2*(t+1):Nat)=k-↑(2*t:Nat)-1 by omega,
      show (↑(2+k:Nat):Int)-↑(2*(t+1):Nat)=k-↑(2*t:Nat) by omega]

def strip (w t : Nat) := evolve (patch w t) t

theorem strip_bit (w t i : Nat) :
    (strip w t).testBit i=ray (row w) t i :=
  evolution _ _ _ (patch_bit w t) i

def seen (w : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => strip w t ||| seen w t

theorem signal {w p i : Nat} (h : (seen w p).testBit i=true) :
    ∃ t : Nat, t<p ∧ ray (row w) t i=true := by
  induction p with
  | zero => simp [seen] at h
  | succ p ih =>
    rw [seen,Nat.testBit_or,strip_bit,Bool.or_eq_true] at h
    rcases h with a|a
    · exact ⟨p,by omega,a⟩
    obtain ⟨t,l,e⟩ := ih a
    exact ⟨t,by omega,e⟩

end Rule30.CounterBranch
