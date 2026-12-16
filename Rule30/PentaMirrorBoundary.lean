import Rule30.PentaMirrorScreen

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate sparse)
open Toll.Station (machine cable lifted uniform initialMask)
open Rule30.HiddenTile.Holly.Home (period)
variable (p : Two.CM.Table) (σ : Two.CM.State)
open Toll.Station (Driven Driver)
variable {Q : Type} {u : Driver Q} {m : Nat → Row}

/-- A low immediately east of an output forces that output to depend
only on the western and central predecessor cells. -/
theorem sealed (x : Row) (i : Int) (h : step x (i+1)=false) :
    step x i=xor (x (i-1)) (x i) := by
  rw [step,show i+1-1=i by omega,localRule] at h
  rw [step,localRule]
  cases a : x i <;> cases b : x (i+1) <;> simp [a,b] at h ⊢

theorem evenPacket {x : Row} {s : Two.Feedback.Five.State}
    (g : Packet.Has x 0 8 (Two.Feedback.Five.packet s)) : x 0=false := by
  have e : ∀r : Two.Feedback.Five.State,(Two.Feedback.Five.packet r).testBit 0=false := by
    decide +kernel
  exact (g 0 (by decide)).symm.trans (e s)

theorem dateOf (u : Driver Q) (m : Nat → Row) {t : Nat}
    (a : u.extra m (t+1)=true) : ∃k,t+1=period*(k+1) := by
  let j := (t+1)%period
  let k := (t+1)/period
  have b : t+1=period*k+j := by unfold k j period;omega
  have r : j<period := by unfold j period;omega
  by_cases z : j=0
  · exact ⟨k-1,by unfold period at *;omega⟩
  rw [b,Driven.interior u m k j (by omega) r] at a
  contradiction


theorem eastLow (g : Driven u m) {t : Nat} (a : u.extra m (t+1)=true) :
    step (m t) 0=false ∧ m (t+1) 0=false := by
  obtain ⟨k,h⟩ := dateOf u m a
  have v := evenPacket (g.visits k).next.data
  rw [Toll.Station.prior,if_neg (Nat.succ_ne_zero _),←h,Nat.add_sub_cancel] at v
  rw [g.update t 0,v]
  exact ⟨rfl,rfl⟩


end Rule30.Penta.Mirror
