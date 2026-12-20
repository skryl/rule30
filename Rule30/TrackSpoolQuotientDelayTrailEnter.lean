import Rule30.TrackSpoolQuotientDelayTrailData

/-!
The same orbit supplies the receiver state, the parity bit,
and all of the unboundedly many possible serial read positions.
No suffix bit can change any of the receiver's requested phases.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave
open LampStop.Octave.Rank
open LampStop.Octave.Half
open HiddenFollow.Phase

namespace Format
variable (f : Format)

theorem enter (v : Code) (k m : Nat) (a : Bool) (w : Word)
    (h : m≤f.limit) (r : k≤f.base) (g : Pace.Halve.value v=a.toNat+2*(m+f.pack 0 w)) :
    let n := f.level w.length
    let x := f.panel.board v n
    let t := Spread.time v n
    let y := frame x t
    f.Track y 0 m w ∧ Strip x (0-↑f.panel.width) f.panel.width f.panel.word ∧
    Band.Idle LampStop.Octave.Half.clock x 0 t ∧
    Strip y 0 (Pace.Charge.room a) (Pace.Charge.word a) ∧
    ∃j,t=146+68*j ∧ j%2^k=m%2^k := by
  have p : parity (Pace.Halve.value v)=a := by
    rw [parity,g];cases a <;> simp <;> omega
  have u : Pace.Halve.value v/2=m+f.pack 0 w := by
    rw [g];cases a <;> simp <;> omega
  have z := f.panel.contact v (f.level w.length)
  dsimp only at z ⊢
  rw [p] at z
  refine ⟨f.runTrack _ _ _ h u,(f.panel.ready _ _).2,(f.panel.placed _ _).1,z,?_⟩
  have l := f.rank w.length
  obtain ⟨q,c⟩ : 2^k ∣ Pace.age (Spread.align v (f.level w.length)) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k≤f.level w.length)) (Spread.neutral _ _).1
  obtain ⟨d,b⟩ : 2^k ∣ f.pack 0 w :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by rw [level];exact r : k≤f.level 0)) (f.multiple _ _)
  rw [Spread.time,Pace.Halve.time,(Spread.neutral v _).2,u,c,b]
  exact ⟨_,rfl,by rw [Nat.add_comm (2^k*q),Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]⟩
end Format

variable (a b c d : Bool) (w : Word)

theorem small (b c d : Bool) : Next.index b c d≤scheme.limit := by
  cases b <;> cases c <;> cases d <;> decide

theorem installed :
    let y := pulse a b c d w
    scheme.Track y 0 (Next.index b c d) w ∧
    y (-21)=(b ^^ c ^^ d) ∧ Head y a b c ∧ Blank y ∧
    Next.Lane y a b c d ∧ ∀e,Next.Lane (put y 8 e) e b c d := by
  obtain ⟨s,z,h,v,j,t,p⟩ := scheme.enter _ 9 _ a w (small b c d) (by decide) (charged a b c d w)
  refine ⟨s,?_⟩
  unfold pulse source time depth
  rw [t] at h v ⊢
  exact ⟨Next.decoded (Next.gate z h v p),Next.handoff z h v p⟩

theorem capacity (b c d : Bool) : Next.index b c d<scheme.cap 0 := by
  rw [Format.cap]
  exact Nat.lt_succ_of_le (small b c d)

theorem safe :
    ∀t≤20,scheme.Keeps (frame (pulse a b c d w) t) 0 w :=
  fun t l => scheme.visible (capacity b c d) t l (installed a b c d w).1

theorem independent (e : Bool) :
    let y := put (pulse a b c d w) 8 e
    Next.Lane y e b c d ∧ scheme.Track y 0 (Next.index b c d) w := by
  obtain ⟨s,_,_,_,_,u⟩ := installed a b c d w
  exact ⟨u e,scheme.shield (capacity b c d) s 8 (by decide) e⟩

end Rule30.TrackSpool.Quotient.Delay.Trail
