import Rule30.QuickMixerBeatAlarm
import Rule30.Plan.Packed

/-! There need be no end to the eastern input at all. Only the
fixed rail through site 16 is prescribed. -/
namespace Rule30.Quick.Seven.Mixer.Beat
open Lifetime (Box InBox)
open Sampler (front rear rest)
open Decade (Rail packed)
set_option maxRecDepth 6000
open Plan.Packed (pack pack_bit)

def installed (z : Row) := ∀i,i≤16 → z i=Delay.initial 39592 i

theorem bound {z y : Row} {n : Nat} (a : ∀i,i≤(n:Int) → z i=y i)
    (t : Nat) (i : Int) (l : i+t≤n) : run z t i=run y t i := by
  induction t generalizing i with
  | zero => exact a _ (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

variable {z : Row} (g : installed z)

include g in
theorem imitate (n : Nat) :
    ∃x,InBox x (rear false 0) ∧ ∀i,i≤(n:Int) → z i=Delay.initial x i := by
  let x := pack (fun i => z (1+↑i)) (16+n)
  have e : x%65536=39592 := by
    change x%2^16=(39592:Nat)%2^16
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases h : j<16
    · unfold x
      rw [pack_bit,g _ (by omega),Delay.initial,setUp,Decade.east,decide_eq_true (by omega : j<16+n)]
      simp
    simp [h]

  refine ⟨x,⟨⟨39,by decide⟩,e.trans (by decide +kernel)⟩,?_⟩
  intro i p
  by_cases u : i≤0
  · rw [g _ (by omega)]
    simp [Delay.initial,setUp,packed,u]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Delay.initial,setUp,Decade.east]
  unfold x
  rw [pack_bit,decide_eq_true (by omega : j<16+n),Bool.true_and]

include g in
theorem openClock : Exact z := by
  intro t
  obtain ⟨x,m,c⟩ := imitate g (t+16)
  have clock : Exact (Delay.initial x) := exactClock (wired (n:=1) period) m
  rw [trace,bound c t 1 (by omega),←trace,clock t]
  have a (k : Nat) (e : t=102+108*k) :
      Heard (Delay.initial x) k ↔ Heard z k := by
    have i (j : Nat) (l : j≤k) : input z j=input (Delay.initial x) j :=
      bound c _ _ (by omega : (10:Int)+↑(49+108*j : Nat)≤↑(t+16 : Nat))
    have f : flag z 0=flag (Delay.initial x) 0 :=
      bound c _ _ (by omega : (7:Int)+↑(30+108*0 : Nat)≤↑(t+16 : Nat))
    rw [Heard,Heard,f]
    exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun u => by rw [i j u])
  exact exists_congr fun k => and_congr_right (a k)

end Rule30.Quick.Seven.Mixer.Beat
