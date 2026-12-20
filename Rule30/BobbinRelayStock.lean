import Rule30.BobbinRelayFold

/-!
A completely specified western period of 101 and a blank east.
The data length is linear in the number of input bits. The initial
gate and each individual data command can be varied independently.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Finite
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass (bit)
open Quad.Command.BobbinStation.Bank
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def patch (duration : Word → Nat) (input : Word → Row) :=
  Serial.plate (fun w => Serial.left (duration w)) (fun w => (2580-Serial.left (duration w)).toNat) input

theorem patched (duration : Word → Nat) (input : Word → Row) (w : Word)
    (h : ∀ k : Nat,input w (Serial.left (duration w)-1-↑k)=bit (-↑k))
    (a : ∀j,2580≤j → input w j=false) : (patch duration input).row w=input w := by
  funext j
  rw [Encoding.row]
  simp only [patch,Serial.plate,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [Serial.west.read,←h,show Serial.left (duration w)-1-↑(Serial.left (duration w)-j-1).toNat=j by omega]
  split
  · rw [show Serial.left (duration w)+↑(j-Serial.left (duration w)).toNat=j by omega]
  rw [a _ (by omega)]
  simp [Serial.east,Period.read]

theorem clear (x : Row) (p q : Bool) (j : Int) (l : 2580≤j) : Gate.load x p q j=false := by
  rw [Gate.load,if_neg (by omega)]
  have z : ∀ p q,Gate.bits p q<2^30 := by decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (z p q) (Nat.pow_le_pow_right (by decide) (by omega)))

def span (v : Word) := 5525+anchor (plan (v.drop 2)).length
def input (v : Word) := board (v.drop 2) (letter v 0) (letter v 1)
def encoding := patch span input

theorem prepared (w : Word) (p q : Bool) : encoding.row (p::q::w)=board w p q :=
  patched span input (p::q::w) (outside (initial w p q)) (clear (lead w) p q)

theorem bound (w : Word) (p q : Bool) :
    (encoding.data (p::q::w)).length≤1489000+2127833*w.length := by
  rw [encoding,patch,Serial.plate,List.length_ofFn,span,show (p::q::w).drop 2=w by rfl,size]
  unfold Serial.left anchor period
  omega

theorem pair (w : Word) (p q a b : Bool) (j : Int) :
    encoding.row (p::q::w) j≠encoding.row (a::b::w) j ↔
      (j=2568 ∧ p≠a) ∨ (j=2570 ∧ q≠b) := by
  rw [prepared,prepared]
  exact Gate.orthogonal (lead w) p q a b j

theorem contact (w : Word) (p q : Bool) :
    run (board w p q) 13 2562=(p && q) := Gate.contact (wired w) p q

theorem diagnose (w : Word) (p q a : Bool) (t : Nat) :
    let z := Gate.clamp (board w p q) a
    (found z t ↔ Fired w a (13+t)) ∧ (detector.fires (run z t) ↔ Fired w a (13+t)) := by
  have h := Gate.resume (wired w) p q a
  rw [Bool.false_xor] at h
  have z : Loaded (run (Gate.clamp (board w p q) a) 5512) (plan w) (code a) := h
  have r := observe z (by decide) t
  have e : Report (plan w) (code a) 5512 t ↔ Report (plan w) (code a) 5525 (13+t) := by
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => by omega
  rw [e,emitted] at r
  exact r

theorem controls (w : Word) (p q : Bool) :
    detector.fires (run (board w p q) 76027) ↔ run (board w p q) 13 2562=true := by
  rw [(allTicks w p q 76027).2,contact]
  constructor
  · rintro ⟨k,_,h,t⟩
    unfold Gate.stamp period at t
    rw [show k=0 by omega,total] at h
    simpa using h
  intro h
  exact ⟨0,by omega,by simp [total,h],.inl rfl⟩

theorem override (w : Word) (p q a : Bool) :
    detector.fires (run (Gate.clamp (board w p q) a) 76014) ↔ a=true := by
  rw [(diagnose w p q a 76014).2]
  constructor
  · rintro ⟨k,_,h,t⟩
    unfold Gate.stamp period at t
    rw [show k=0 by omega,total] at h
    simpa using h
  intro h
  exact ⟨0,by omega,by simp [total,h],.inl rfl⟩

theorem fixed :
    encoding.left=Serial.west ∧ encoding.right=Serial.east ∧
    ∀ w p q, (encoding.data (p::q::w)).length≤1489000+2127833*w.length ∧
      ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ detector.eventually (encoding.row (p::q::w))) ∧
      ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ ∃ t,found (encoding.row (p::q::w)) t) := by
  refine ⟨rfl,rfl,fun w p q => ⟨bound w p q,?_⟩⟩
  rw [prepared]
  exact physical w p q

end Rule30.ForwardLoom.Bobbin.Relay.Finite
