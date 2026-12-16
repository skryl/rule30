import Rule30.TrackNativeAdmit

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

def stopDepth (u : Word) (j : Nat) := depth u j-2*pad u
def Low (u : Word) (a d : Nat) := First (fun i => raw u a i=false) 0 d
def Seen (u : Word) (a d : Nat) := ∃s,Admitted u s ∧ s<a ∧ Low u s d

variable {u : Word} (h : u≠[]) {a j d : Nat}

theorem shiftedBit (u : Word) (a d : Nat) :
    raw u a d=run (Ruler.frame (input u) a) (delay d)
      (-(pad u:Int)-↑d+↑(delay d)) := by
  rw [raw,run_add]
  unfold Ruler.frame
  rw [shifted]
  congr 1;unfold boundary;omega

include h in
theorem scan (w : Admitted u a) : Low u a (stopDepth u (level a)) := by
  have l := large h (admitted w)
  have y := ruler u a w.1
  let D := stopDepth u (level a)
  have e : (pad u:Int)-↑(depth u (level a))= -(pad u:Int)-↑D := by
    unfold D stopDepth;omega
  rw [e] at y
  refine ⟨Nat.zero_le _,?_,?_⟩
  · have z := (y.after (delay D)).1
    rw [high u D] at z
    change raw u a D=false
    rw [shiftedBit]
    exact Bool.eq_false_iff.mpr z
  intro i _ p v
  rw [shiftedBit,(y.after _).2 _ (by change i<D at p;omega),high u i] at v
  cases v

include h in
theorem cutoff (w : Admitted u a) (g : Low u a d) : delay d≤a := by
  rw [g.unique (scan h w)]
  have y := near u (level a)
  have z := boundAge w.1
  unfold delay stopDepth;omega

include h in
theorem latch (w : Admitted u a) (g : Low u a d) :
    Seen u a d ↔ Known u a (2*pad u+d) := by
  have e := g.unique (scan h w)
  have z := large h (admitted w)
  have y : 2*pad u+d=depth u (level a) := by unfold stopDepth at e;omega
  constructor
  · rintro ⟨s,x,p,t⟩
    have q := large h (admitted x)
    have r := t.unique (scan h x)
    exact ⟨s,x.1,p,by
      rw [show 2*pad u+d=depth u (level s) by unfold stopDepth at r;omega]
      exact TrackSeed.exact u s x.1⟩
  rintro ⟨s,l,p,t⟩
  have f := t.unique (TrackSeed.exact u s l)
  have r : level s=level a := by
    rcases Nat.lt_trichotomy (level s) (level a) with v|v|v
    · have := growing u v;omega
    · exact v
    have := growing u v;omega
  have x : Admitted u s := ⟨l,(eligible l).mpr (r.symm ▸ admitted w)⟩
  refine ⟨s,x,p,?_⟩
  rw [e,←r];exact scan h x

end Rule30.TrackNative
