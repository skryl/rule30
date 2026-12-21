import Rule30.TrackSpoolSpindlePortalLoop
import Rule30.Packet

/-!
Rank one is a literal one-cell control. Its action is a conditional
flip of its immediate western neighbor. The general packet edit
therefore gives a one-cell intervention at every other strobe.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

private def flatWord := ((2^258-1)/3:Nat) <<< 16

private theorem strip : Packet.Has HeadPilot.flat (-16) 274 flatWord := by
  have e : Plan.Packed.pack (fun i=>decide (16≤i ∧ i%2=0)) 274=flatWord := by
    decide +kernel
  intro i h
  rw [←e,Plan.Packed.pack_bit,decide_eq_true h,Bool.true_and,HeadPilot.flat,
    Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

private theorem findTap {j : Nat} {p : Int} (l : p< -2)
    (h : q.stream (2^j) p=true)
    (u : ∀z,p<z → z< -2 → q.stream (2^j) z=false) :
    q.tap j=p := by
  have a := q.active j 1
  rw [Nat.mul_one,decide_eq_true (by decide)] at a
  have g := negative j
  have z := (q.blank j (q.stream (2^j))).mp ((q.reset (2^j) j).mpr (Nat.dvd_refl _))
  by_cases x : q.tap j<p
  · exact False.elim (Bool.noConfusion (h.symm.trans (z.2 p x (by omega))))
  by_cases y : p<q.tap j
  · exact False.elim (Bool.noConfusion (a.symm.trans (u _ y (by omega))))
  omega

private theorem samples :
    (∀i : Nat,i<16 → q.stream 2 (-16+↑i)=(0xc003:Nat).testBit i) ∧
    (∀i : Nat,i<16 → q.stream 4 (-16+↑i)=(0xc001:Nat).testBit i) := by
  have p := (strip.after (m:=16) 65 (by decide)).replace (m:=16) (b:=0xc003)
    (by decide) (by decide +kernel)
  have r := (strip.after (m:=16) 129 (by decide)).replace (m:=16) (b:=0xc001)
    (by decide) (by decide +kernel)
  constructor
  · intro i hi
    rw [HeadPilot.reference,Ruler.frame,p i hi]
    congr 1;omega
  intro i hi
  rw [HeadPilot.reference,Ruler.frame,r i hi]
  congr 1;omega

theorem adjacent : q.tap 1= -15 ∧ q.tap 2= -16 := by
  constructor
  · apply findTap (by decide)
    · exact samples.1 1 (by decide)
    intro z l u
    have e : ∀i : Fin 14,2≤i.val → (0xc003:Nat).testBit i.val=false := by decide +kernel
    change q.stream 2 z=false
    rw [show z= -16+↑(z+16).toNat by omega,samples.1 (z+16).toNat (by omega)]
    exact e ⟨(z+16).toNat,by omega⟩ (by change 2≤(z+16).toNat;omega)
  apply findTap (by decide)
  · exact samples.2 0 (by decide)
  intro z l u
  change q.stream 4 z=false
  have e : ∀i : Fin 14,1≤i.val → (0xc001:Nat).testBit i.val=false := by decide +kernel
  rw [show z= -16+↑(z+16).toNat by omega,samples.2 (z+16).toNat (by omega)]
  exact e ⟨(z+16).toNat,by omega⟩ (by change 1≤(z+16).toNat;omega)

theorem inverted : bias 1=true := by
  rw [bias,hi,adjacent.2]
  exact samples.1 0 (by decide)

theorem single (x : Row) (z : Int) :
    swap 1 x z=if z= -15 then !(x z) else x z := by
  have e := adjacent
  by_cases u : z= -15
  · rw [if_pos u,u,←e.1]
    exact (control 1 x).1
  rw [if_neg u,support 1 x z (by rw [show 1+1=2 by decide];omega)]


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
