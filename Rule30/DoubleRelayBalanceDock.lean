import Rule30.DoubleRelayBalanceDigits

/-!
Combine an independent western phase with the approaching X head.
Every passage uses the same physical cell for the zero result, the
PC and the subsequent physical choice of arithmetic.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Packet Plan.Packed
open Contact (aim shard Before Gap)

def slab (u : Row) (r : Nat) : Row := fun j =>
  if j<aim r then u j else shard.testBit (j-aim r).toNat

def seed (x y : Nat) := Contact.place (slab (load y) x) x

structure Dock (x u : Row) (r : Nat) : Prop where
  header : Upper u
  lower : Before x u (aim r)
  packet : Has x (aim r) 48 shard

variable {x u : Row} {r : Nat}

theorem setup (h : Upper u) (r : Nat) : Dock (slab u r) u r := by
  refine ⟨h,fun _ hj => if_pos hj,?_⟩
  intro i _
  rw [slab,if_neg (by omega),show (aim r+↑i-aim r).toNat=i by omega]

theorem westSeed (r y : Nat) (j : Int) (hj : j<edge y-512*(r:Int)) :
    seed r y j=ink j := by
  rw [seed,Contact.place,slab,if_pos (by unfold edge at hj;unfold aim;omega),west _ _ (by omega),ink,ink]
  simp only [show (j+512*(r:Int))%2=0 ↔ j%2=0 by omega]

theorem eastSeed (r y : Nat) (j : Int) (hj : 68+512*(r:Int)≤j) :
    seed r y j=false := by
  rw [seed,Contact.place,slab,if_neg (by unfold aim;omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : shard<2^48)
    (Nat.pow_le_pow_right (by decide) (by unfold aim;omega)))

theorem Dock.front (h : Dock x u r) : Gap x (aim r) := by
  constructor
  · simpa using (h.packet 0 (by decide)).symm
  intro j a b
  exact (h.lower _ b).trans (h.header.blank j a)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem clocked : agree 48 (evolve (join 1 1024 0 shard) 512) shard=true := by
  decide +kernel

theorem Dock.step (h : Dock x u (r+1)) :
    Dock (frame x 512) (frame u 512) r := by
  have z : Has x (aim r) 1024 0 := by
    intro i hi
    rw [Nat.zero_testBit,h.front.blank _ (by unfold aim;omega) (by unfold aim;omega)]
  have p := h.packet
  rw [show aim (r+1)=aim r+↑(1024:Nat) by unfold aim;omega] at p
  have s := ((z.append p).after (m:=48) 512 (by decide)).replace (by decide) clocked
  refine ⟨h.header.cycle,fun j hj => h.lower.flow _ j (by unfold aim at *;omega),?_⟩
  intro i hi
  rw [s i hi,frame]
  congr 1;omega

theorem Dock.iter (h : Dock x u r) (i : Nat) (le : i≤r) :
    Dock (frame x (512*i)) (frame u (512*i)) (r-i) := by
  induction i with
  | zero => simpa [Ruler.origin] using h
  | succ i ih =>
    have s := ih (by omega)
    rw [show r-i=r-(i+1)+1 by omega] at s
    rw [Nat.mul_succ,Ruler.add,Ruler.add u]
    exact s.step

theorem Dock.window (h : Dock x u r) :
    Has x (-2) 70 (Contact.window (low u) (Machine.high u) (decide (r=0))) := by
  have w : Has x (-2) 22 (word true (low u) (Machine.high u)) := by
    intro i hi
    rw [h.lower _ (by unfold aim;omega),h.header.code _ (by omega),
        show ((-2:Int)+↑i+2).toNat=i by omega]
  apply w.append (m:=48)
  cases r
  · exact h.packet
  rename_i r
  rw [decide_eq_false (by omega),if_neg (by decide)]
  intro i hi
  rw [Nat.zero_testBit,h.front.blank _ (by omega) (by unfold aim;omega)]

theorem Dock.input (h : Dock x u r) (j : Int) (hj : j<20) : x j=u j :=
  h.lower _ (by unfold aim;omega)

theorem Dock.command (h : Dock x u r) (e : Bool) :
    let v := Contact.revise x e
    let z := decide (r=0) ^^ e
    frame v 2 20=z ∧ raw (Contact.write v)=(raw u+(!z).toNat)%4 := by
  obtain ⟨_,_,_,p,_,_,a,b⟩ := Contact.gate h.window e
  dsimp only
  rw [raw,raw,a,b]
  refine ⟨p,?_⟩
  cases low u <;> cases Machine.high u <;> cases decide (r=0) <;> cases e <;> decide

theorem Dock.continue (h : Dock x u (r+1)) :
    low (frame x 512)=low (Contact.write x) ∧
    Machine.high (frame x 512)=Machine.high (Contact.write x) := by
  have p : low (frame x 512)=low (frame u 512) := h.step.input _ (by decide)
  have q : Machine.high (frame x 512)=Machine.high (frame u 512) := h.step.input _ (by decide)
  obtain ⟨_,_,_,_,_,_,a,b⟩ := Contact.gate h.window false
  rw [p,q,pair,h.header.code.step.step.bits.2.1,h.header.code.step.step.bits.2.2]
  simp [Contact.revise] at a b
  exact ⟨by simpa using a.symm,by simpa using b.symm⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
