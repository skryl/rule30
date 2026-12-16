import Rule30.QueueDialTallGuard

/-! What the simultaneous detector does and does not establish. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
open Vote (Bits)
open Ruler (frame)
open Flare.Focus.Path (live)

def trial (x : Row) (v : Bits) : Row := fun i =>
  if i=Common.pin then !v.a else if i=Common.pin+6 then !v.b
  else if i=Common.pin+17 then v.c else x i

theorem independent (x : Row) (w : Bits) :
    strobe (trial x w)=strobe x ∧ Common.read (trial x w)=w := by
  constructor
  · apply blind
    intro i h a b c
    rw [trial,if_neg (by unfold base;omega),if_neg (by unfold base;omega),
      if_neg (by unfold base;omega)]
  simp [Common.read,trial,show Common.pin+6≠Common.pin by omega,
    show Common.pin+17≠Common.pin by omega]

theorem replaced (v w : Bits) :
    signal (trial (frame Common.core.x (Common.launch v)) w)=w.result := by
  obtain ⟨s,p⟩ := independent (frame Common.core.x (Common.launch v)) w
  rw [signal,s,p,(first v).2.2.1,Bool.true_and]

theorem atCommand (v : Bits) (i : Nat) (h : live Tri.machine (Tri.tape v) i) :
    signal (frame Common.core.x (Common.instant v i))=true ↔
      i=8 ∧ Halts CTS.next CTS.halted (Tri.start v) := by
  constructor
  · intro p
    have r := (allTimes _).mp (Bool.and_eq_true _ _ |>.mp p).1
    obtain ⟨w,q⟩ := r
    have e : i=8 := (Common.atCommand v i h).mp ((Common.schedule _).mpr
      ⟨w,by unfold Common.cycle at q;unfold Common.span;omega⟩)
    rw [e,Common.slot] at p
    exact ⟨e,(first v).2.2.2.2.mp p⟩
  rintro ⟨rfl,p⟩
  rw [Common.slot]
  exact (first v).2.2.2.2.mpr p

theorem overlap :
    ¬Halts CTS.next CTS.halted (Tri.start Common.anchor) ∧
    ∃t, Common.start Common.anchor<t ∧ signal (frame Common.core.x t)=true ∧
      ∀i, live Tri.machine (Tri.tape Common.anchor) i → Common.instant Common.anchor i≠t := by
  have q : ¬Halts CTS.next CTS.halted (Tri.start Common.anchor) :=
    fun p => (by decide : Common.anchor.result≠true) ((Tri.verdict _).mp p)
  let v : Bits := ⟨true,true,false⟩
  have s := (first v).2.2.2.2.mpr ((Tri.verdict v).mpr (by rfl))
  refine ⟨q,Common.launch v,by unfold v;decide,s,?_⟩
  intro i a e
  rw [←e] at s
  exact q ((atCommand _ _ a).mp s).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tall
