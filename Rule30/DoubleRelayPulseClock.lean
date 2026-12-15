import Rule30.DoubleRelayPulseRaw

/-! Excluding every earlier tick at the next four sites. The two free bits
are the current gate and the bit just east of the guard. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


open Rotor.Front.Pair.Compass.DoubleTape

def ext (d : Digit) (k : Fin 3) (q u : Bool) :=
  base d k + 2^39*q.toNat + 2^41*u.toNat

private theorem agree (d : Digit) (k : Fin 3) (q u : Bool) (i : Fin 39) :
    (ext d k q u).testBit i.val=(base d k).testBit i.val := by
  decide +revert +kernel

private theorem tail (d : Digit) (k : Fin 3) (q u : Bool) :
    let w := ext d k q u
    w.testBit 39=q ∧ w.testBit 40=true ∧ w.testBit 41=u := by
  decide +revert +kernel

private theorem cold (d : Digit) (k : Fin 3) (q u : Bool) (t : Fin 13) :
    let z := evolve (ext d k q u) t.val
    ((!z.testBit (16-t.val)) && (!z.testBit (25-t.val)) &&
      z.testBit (26-t.val) && (!z.testBit (29-t.val)))=false := by
  decide +revert +kernel

variable {x : Row} {m t : Nat} {ds : Tape} {d : Digit}

theorem envelope (a : Armed x (d::ds) (target m)) :
    ∃ k, decide (k=2)=ds.isEmpty ∧ ∀ (t : Nat) (j : Int), -39≤j-t → j+t≤2 →
      run x t j=(evolve (ext d k (x 0) (x 2)) t).testBit ((j+39).toNat-t) := by
  obtain ⟨k,f,e⟩ := field a.next.1
  have b : Fits (OutPort.tape ds (target m)) (-17) 17 (tag k) :=
    fun i hi => (a.next.1.base _ (by omega)).symm.trans (f i hi)
  let w := ext d k (x 0) (x 2)
  have eq (i : Int) (lo : -39≤i) (hi : i≤2) : x i=Seal.image 39 w i := by
    by_cases neg : i<0
    · rw [recover a b _ lo neg]
      exact (agree d k _ _ ⟨(i+↑(39:Nat)).toNat,by omega⟩).symm
    obtain ⟨r,s,v⟩ := tail d k (x 0) (x 2)
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact r.symm
    · exact a.guard.trans s.symm
    exact v.symm
  refine ⟨k,e,?_⟩
  intro t j lo hi
  rw [light_cone (y:=Seal.image 39 w) (fun i h e => eq i (by omega) (by omega))]
  have r := (Seal.image.filled 39 w).after t ((j+39).toNat-t)
  rwa [frame,show -↑(39:Nat)+↑((j+39).toNat-t:Nat)+↑t=j by omega] at r

theorem early (a : Armed x (d::ds) (target m)) (l : t<13) :
    flash (run x t) (-9)=false := by
  obtain ⟨k,_,r⟩ := envelope a
  have bits (j : Int) (lo : -23≤j) (hi : j≤ -10) := r t j (by omega) (by omega)
  rw [flash,bits _ (by decide) (by decide),bits _ (by decide) (by decide),
    bits _ (by decide) (by decide),bits _ (by decide) (by decide)]
  exact cold d k _ _ ⟨t,l⟩

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse
