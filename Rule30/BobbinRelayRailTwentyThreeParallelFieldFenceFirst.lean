import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceLimit

/-! Exact first change, with the receiver moving continuously. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

def First (x : Row) (T : Nat) :=
  12≤T ∧ Bad x (T-12) (line T) ∧ ∀t,t+12<T → ¬Bad x t (line (t+12))

theorem noChange (w : Quiet x 16 k) (t : Nat) (g : 40*(t+12)+206≤27*k-27) :
    ¬Bad (row x) t (line (t+12)) := by
  let r := ((↑(t+12:Nat):Int)-line (t+12)-16).toNat
  have e : line (t+12)=↑(t+12:Nat)-↑(16+r:Nat) := by unfold r line;omega
  have p := w t r (by unfold r line;omega) (by unfold r line;omega)
  rw [e,physical]
  exact fun q => q p

variable (a b : Bits) (f : Meter.Program) (c : Bool)

theorem earlier (j : Nat) (p : Meter.Safe a b f c j) :
    Quiet (Meter.tape a b f c) 16 (800*j) := by
  induction j with
  | zero => intro t r l;omega
  | succ j ih =>
    rw [Nat.mul_succ]
    exact adjacent (ih (fun _ h => p _ (by omega))) (block _ _ _ _ j p)

theorem spare (j : Nat) : ∃s,Meter.supply a b f j=prefixTape [false,false] s ∧ Stable s := by
  have p : ∃w,command (a j) (b j) (f j)=[false,false]++w := by
    cases a j <;> exact ⟨_,rfl⟩
  obtain ⟨w,l⟩ := p
  rw [Meter.unpack a b f j,l,loadAppend]
  exact ⟨_,rfl,prepend _ (Meter.steady a b f _)⟩

theorem timeOne (j : Nat) (e : Meter.Safe a b f c j)
    (y : Meter.value a b f c j=0) (v : f j=.down)
    (m : (carries c a b j).toNat+(a j).toNat+(b j).toNat=1) :
    First (row (Meter.tape a b f c)) (540*j+520) := by
  obtain ⟨p,d⟩ := global a b f c j e
  have u := d.trans (Meter.unpack a b f j)
  rw [v] at u
  rw [y] at p
  have h := short (by omega) p.pulses p.mark u (Meter.steady a b f _) (by unfold credit;omega) m
  obtain ⟨l,g⟩ := Meter.position a b f c j e
  have z := g.trans (Meter.unpack a b f j)
  rw [v] at z
  rw [y] at l
  refine ⟨by omega,?_,fun t w => noChange (adjacent (earlier a b f c j e) h) t (by omega)⟩
  rw [show 540*j+520-12=540*j+508 by omega,
    show line (540*j+520)=↑(540*j+508+12:Nat)-↑(16+800*j+778:Nat) by unfold line;omega,
    physical,Echo,Nat.add_assoc (540*j),steps_add,steps_add]
  exact oneStage (by omega) l.mark z (Meter.steady a b f _) m

theorem timeThree (j : Nat) (e : Meter.Safe a b f c j)
    (y : Meter.value a b f c j=0) (v : f j=.down)
    (m : carries c a b j=true) (i : a j=true) (l : b j=true) :
    First (row (Meter.tape a b f c)) (540*j+547) := by
  obtain ⟨p,d⟩ := global a b f c j e
  have u := d.trans (Meter.unpack a b f j)
  obtain ⟨s,bg,sv⟩ := spare a b f (j+1)
  rw [v,i,l,bg] at u
  rw [y,m] at p
  have h := long (by omega) p.pulses p.mark u sv (by unfold credit;omega)
  obtain ⟨q,g⟩ := Meter.position a b f c j e
  have z := g.trans (Meter.unpack a b f j)
  rw [v,i,l] at z
  rw [y,m] at q
  refine ⟨by omega,?_,fun t w => noChange (adjacent (earlier a b f c j e) h) t (by omega)⟩
  rw [show 540*j+547-12=540*j+535 by omega,
    show line (540*j+547)=↑(540*j+535+12:Nat)-↑(16+800*j+818:Nat) by unfold line;omega,
    physical,Echo,Nat.add_assoc (540*j),steps_add,steps_add]
  exact threeStage (by omega) q.mark z (Meter.steady a b f _) (leadingSupply _ _ _ _)

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
