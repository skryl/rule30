import Rule30.PentaTollSwiftWakePulseTable

/-!
Qualify a pulse by a mismatch against the bit eight sites west.
That suppresses every clean background report. Within a store's
visit the same four-site test changes its answer on successive
half-periods of every returning pulse.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 2300000

def beat (z : Row) (t : Nat) := z (path t-2)=true ∧ z (path t-1)=false ∧
  z (path t)≠z (path t-8)

def visible (x : Row) (d t : Nat) := beat (run (move x d) t) t

theorem quiet (d t : Nat) : ¬visible GrowingGate.ether d t := by
  intro h
  apply h.2.2
  rw [shift,shift]
  have e := GrowingGate.spatial t (i:=path t-↑d+↑t) (j:=path t-8-↑d+↑t) (by omega)
  rwa [ray,ray,Int.add_sub_cancel,Int.add_sub_cancel] at e

variable {x : Row} {c : State} (b : Bank x c) {d i t : Nat}

theorem size (g : Budget c) (d i : Nat) : (i+10)*gap i≤epoch b d i := by
  induction i with
  | zero =>
    have p := (early b g d 0).2
    omega
  | succ i ih =>
    have e := (early b g d i).1
    have r := separated b (show i<i+1 by omega)
    have l : (↑d+(b.cell i).site : Int).toNat+3≤(↑d+(b.cell (i+1)).site : Int).toNat := by omega
    have v := Nat.pow_le_pow_right (show (2:Nat)>0 by decide) l
    rw [Nat.pow_add,show 2^3=8 by decide] at v
    change epoch b d i*8≤epoch b d (i+1) at v
    rw [double,Nat.mul_add,Nat.add_mul,Nat.add_mul] at *
    omega

theorem observation (g : Budget c) (a : Visit b d i t) :
    visible x d t ↔ b.drive i t=true ∧
      b.read i t≠ray x t ((b.cell i).site-8) := by
  have l := (early b g d i).2
  have r : (b.cell i).tick≤t := by unfold ready at l;have := a.1;omega
  have z : ray x t ((b.cell i).site-1)=false := (b.exact _).1.1 t r
  have p (j : Int) : run (move x d) t (path t-j)=ray x t ((b.cell i).site-j) := by
    rw [show path t-j=path t+(-j) by omega,reading b g a,show (b.cell i).site+(-j)=(b.cell i).site-j by omega]
  have q := p 0
  simp only [Int.sub_zero] at q
  rw [visible,beat,p 2,p 1,q,p 8,z]
  simp [Bank.drive,Bank.read]

theorem alternating (g : Budget c) (a : Visit b d i t)
    (p : b.drive i t=true) (v : Visit b d i (t+gap i)) :
    visible x d (t+gap i) ↔ ¬visible x d t := by
  have r := (early b g d i).2
  have l : (b.cell i).tick≤t := by unfold ready at r;have := a.1;omega
  have e : b.read i (t+gap i)=(!b.read i t) := b.flip _ _ l
  rw [observation b g a,observation b g v,b.same _ _ l,p,e,b.behind i (by omega) _ l]
  simp

theorem returns (g : Budget c) (d i : Nat) (v : Bool) :
    ∃ t,epoch b d i≤t ∧ t<epoch b d i+2*gap i ∧ b.read i t=v ∧
      ∀ m,m≤i+6 →
        let s := t+gap i*m
        Visit b d i s ∧ b.drive i s=true ∧ (visible x d (s+gap i) ↔ ¬visible x d s) := by
  let s := epoch b d i
  have r := (early b g d i).2
  have p : (b.cell i).tick≤s := by unfold s;unfold ready at r;omega
  obtain ⟨t,h,l,z,u⟩ := both b p v
  rw [double] at l
  refine ⟨t,h,by unfold s at *;omega,u,?_⟩
  intro m q
  have a : b.drive i (t+gap i*m)=true :=
    (b.back i (Nat.le_trans p h) (j:=(b.cell i).site-2) (by omega) m).trans z
  have f := size b g d i
  have k := Nat.mul_le_mul_left (gap i) q
  rw [Nat.mul_comm (i+10),Nat.mul_add] at f
  rw [Nat.mul_add] at k
  have o : 0<gap i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  unfold s at *
  have v : Visit b d i (t+gap i*m) := ⟨by omega,by omega⟩
  exact ⟨v,a,alternating b g v a ⟨by omega,by omega⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
