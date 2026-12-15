import Rule30.WatchHeadCanalAnthemReject
import Rule30.WatchHeadCanalAnthemSource

/-! An unedited negative control. Its input is a single low bit
and it empties after one pop. Both late pairs still read 11 in
the positive run's coordinates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Watched.Control.Seven.Edge
open Sound

variable (n : Nat)

private theorem row {k z : Nat} (h : inspect (fun _ t => t==z) k 0 (seed false)=true) :
    run (board n false) k=lay (site n) k z := by
  obtain ⟨_,y,e,r⟩ := inspected h (site n)
  rw [beq_iff_eq] at e
  rw [e,Nat.zero_add] at r
  exact r

set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

theorem unedited (a : Bool) : readings n (run (board n a))=real a := by
  cases a
  · have r := row n (k:=18) (z:=0x748f1d6717af2e5b08) (by decide +kernel)
    have s := row n (k:=118) (z:=0x72d3183fd5606c0ebae5d859d6d373aa661aabcc6e6) (by decide +kernel)
    have t := row n (k:=254)
      (z:=0x7366ffb7bd59581d32a0b5759a18d62fbe2a10c9c6f15c44314a986515383d8b41986f460b2e7)
      (by decide +kernel)
    rw [readings,run,(inputBit n).2.1,r,s,t,
      show site n+65=site n+1+↑(64:Nat) by omega,upper,
      show site n+164=site n+1+↑(163:Nat) by omega,upper,
      show site n+158=site n+1+↑(157:Nat) by omega,upper,
      show site n+294=site n+1+↑(293:Nat) by omega,upper,
      show site n+292=site n+1+↑(291:Nat) by omega,upper]
    decide +kernel
  rw [←genuine,assigned];rfl

theorem ordinary (a : Bool) : path n (real a)=run (board n a) :=
  natural n _ a (unedited n a)

theorem steady : Prime.Wire.regular n (run (board n false)) := by
  rw [←ordinary]
  exact safe _ _ (by decide)

theorem before (t : Nat) (h : t≤stamp n) :
    Lower (run (board n true) t) 0 (t+n) := by
  induction t with
  | zero => simpa only [site,Int.sub_self] using Fork.westward (base n true) n
  | succ i ih =>
    rw [show i+1+n=i+n+1 by omega]
    exact (ih (by omega)).next (fun g => (first n).2 i (by omega) ((atZero _).mpr g))

theorem broken : Prime.Wire.Broken n (run (board n true)) (stamp n+1) := by
  have p : (stamp n+n)%13=11 := by unfold stamp;omega
  refine ⟨by unfold stamp;omega,fun i l => Sound.normal (before n i (by omega)),?_,?_⟩
  · have z : (stamp n+1+n)%13=12 := by omega
    simp only [beat,ground,Canal.field,z]
    rfl
  exact disturbed (before n _ (by omega)) (first n).1 p

theorem decision (u : Choices) :
    ((∃t,alarmBit.fires (path n u t)) ↔ u=allHigh) ∧
    ((∃t,path n u (t+13) 0≠path n u t 0) ↔ u=allHigh) := by
  by_cases h : u=allHigh
  · rw [h,genuine]
    have a := Prime.Wire.disrupted (broken n)
    refine ⟨iff_of_true ⟨_,a.1⟩ rfl,iff_of_true ⟨stamp n+1-13,?_⟩ rfl⟩
    rw [Nat.sub_add_cancel (broken n).delay];exact a.2.1
  have p := Prime.Wire.normalSafe (safe n u h)
  exact ⟨iff_of_false (fun ⟨t,g⟩ => (p t).1 g) h,
    iff_of_false (fun ⟨t,g⟩ => g (p t).2) h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
