import Rule30.TrackFlagSoloPayload

/-! Alignment and first-row equality are constant over each block.
Arbitrarily late blocks contain a correct certificate in each
alignment, so one of the three delivers a complete certificate. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open TrackFlag
open TrackFlag.Glide (P)
open TrackFlag.Walk.Feed (valid wins)
open Single (Begins)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {a i b : Nat} {w : Word}

theorem same (s : Slate.side a=Slate.side b) : phase a=phase b := by
  have h := congrArg Nat.log2 s
  simp only [Slate.side,Nat.log2_two_pow] at h
  rw [phase,phase,h]

theorem stable (g : Slate.block (P p) a) (l : i<Slate.width a) :
    good p w (a+i) ↔ good p w a := by
  obtain ⟨u,j,_,r,_,_⟩ := Slate.stable g l
  have c := same j
  unfold good
  by_cases h : wins w a
  · have y : wins w (a+i) := r.trans h
    have d := shared g.1 h u y (-8-↑(phase a)) (by have := small a;omega)
    rw [c,←d]
    exact ⟨fun z => ⟨g.1,h,z.2.2⟩,fun z => ⟨u,y,z.2.2⟩⟩
  have y : ¬wins w (a+i) := fun f => h (r.symm.trans f)
  simp [h,y]

theorem tall (q cut bound i : Nat) (v : i<3) :
    ∃b,cut<b ∧ Slate.enabled q b ∧ b=2^b.log2 ∧ bound≤Slate.side b ∧ phase b=i := by
  let d := 4*(cut+bound+q.log2+1)+(2-i)
  let s := 16*2^(2*d)
  let b := 2^s
  have y : b.log2=s := Nat.log2_two_pow
  have a : d<2^d := Nat.lt_two_pow_self
  have k : 2*d<2^(2*d) := Nat.lt_two_pow_self
  have u : s<b := Nat.lt_two_pow_self
  have f : Slate.order b=d := by
    rw [Slate.order,y,show s/16=2^(2*d) by unfold s;omega,Nat.log2_two_pow]
    omega
  refine ⟨b,?_,?_,by rw [y],?_,?_⟩
  · unfold s d at *
    omega
  · rw [Slate.enabled,y]
    unfold s d at *
    omega
  · rw [Slate.side,f]
    unfold d at *
    omega
  rw [phase,f]
  unfold d
  omega

theorem offer (p : CTS.Program) (w : Word) (cut i : Nat) (v : i<3)
    (h : Halts CTS.next CTS.halted (CTS.initial p w)) :
    ∃a,cut<a ∧ Slate.block (P p) a ∧ wins w a ∧ phase a=i ∧
      Slate.accepts p (Slate.side a) (Slate.ticket a) := by
  obtain ⟨bound,t⟩ := Slate.squares p w h
  obtain ⟨b,l,d,k,u,z⟩ := tall (P p) cut bound i v
  obtain ⟨x,g,e,y⟩ := t _ u
  obtain ⟨a,r,f,m,j⟩ := Slate.place d k g
  exact ⟨a,by omega,f,by rwa [wins,Slate.ask,j,m],(same m).trans z,by rwa [m,j]⟩

theorem certificate (r : Begins p) (w : Word) (cut : Nat)
    (h : Halts CTS.next CTS.halted (CTS.initial p w)) :
    ∃a,cut<a ∧ Slate.block (P p) a ∧ good p w a ∧ Slate.accepts p (Slate.side a) (Slate.ticket a) := by
  obtain ⟨b,_,g,y,_,_⟩ := offer p w cut 0 (by decide) h
  obtain ⟨i,v,z⟩ := first r g.1 y
  obtain ⟨a,l,f,k,m,j⟩ := offer p w cut i v h
  have q := shared g.1 y f.1 k (-8-↑i) (by omega)
  exact ⟨a,l,f,⟨f.1,k,by rwa [m,←q]⟩,j⟩

end Rule30.TrackPairRead.Solo
