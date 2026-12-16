import Rule30.TrackRayLaunch

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackPointer (Notice)

def Pulse (x : Row) (b : Int) (t : Nat) (i : Int) (T : Nat) :=
  ∃d,Ray (run x t) (b+t) d ∧ i=b-d ∧ t+d/2≤T

def Report (P : CTS.Program) (x : Row) (n T : Nat) :=
  ∃b q,Tip x b ∧ (∀t,t≤n → Pulse x b t (q t) T) ∧ Notice q 0 (Init P q) n

variable {u : Word} {b i : Int} {n t T : Nat} {P : CTS.Program}

theorem initTip (u : Word) : Tip (encode u) (-anchor u) := by
  simpa [tip,run] using top u 0

theorem Tip.unique {x : Row} {a b : Int} (e : Tip x a) (f : Tip x b) : a=b := by
  rcases Int.lt_trichotomy a b with l|l|l
  · have := e.2 _ l;rw [f.1] at this;cases this
  · exact l
  have := f.2 _ l;rw [e.1] at this;cases this

theorem pulse (e : Tip (encode u) b) :
    Pulse (encode u) b t i T ↔ i=reading u t ∧ t+length u t/2≤T := by
  rw [Pulse,e.unique (initTip u),show -anchor u+↑t=tip u t by unfold tip;omega]
  have k : reading u t= -anchor u-↑(length u t) := by rw [reading,index,tap,length];omega
  rw [k]
  constructor
  · rintro ⟨d,g,z,f⟩
    have := First.unique g (denied u t)
    subst d
    exact ⟨z,f⟩
  rintro ⟨z,f⟩
  exact ⟨_,denied u t,z,f⟩

theorem delivered (z : Report P (encode u) n T) : TrackPointer.Ack P (encode u) n := by
  obtain ⟨b,q,e,g,v⟩ := z
  have h : Same q (reading u) n := fun t l => ((pulse e).mp (g t l)).1
  have f := v.replace h
  rw [show Init P q=Init P (reading u) by unfold Init;rw [h 0 (Nat.zero_le _)]] at f
  exact (TrackPointer.test (installed u)).mpr f

theorem bounded (l : epoch u+2*n≤T) (z : TrackPointer.Ack P (encode u) n) :
    Report P (encode u) n T := by
  refine ⟨_,reading u,initTip u,?_,(TrackPointer.test (installed u)).mp z⟩
  intro t p
  exact (pulse (initTip u)).mpr ⟨rfl,Nat.le_trans (finish u t) (by omega)⟩

end Rule30.TrackRay
