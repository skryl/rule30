import Rule30.DoubleTapeProbeLogic

/-! The nonlinear result is already written at tick 22. Replacing
both operands on their physical cells at tick 21 gives a new valid
register, still retaining the actual result of the next tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Panel
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

variable {x y : Row} {u v w : Bool} {n : Nat}

private def early (u v w : Bool) :=
  w.toNat+2*(mid u v).toNat+4*(!u).toNat

private theorem window (h : Ready x u v w n) :
    Fits (frame x 21) (-17) 3 (early u v w) := by
  have ok : ∀ a b c : Bool, let z := bits a b c
    z<2^15 ∧ 15≤Quick.clear (z ||| (3415 <<< 15)) 27 9 ∧
    17≤Quick.clear (nine z 15) 19 2 := by decide +kernel
  have q : ∀ a b c d : Bool, let z := Wheel.panel (bits a b c) 15 d
    3≤Quick.clear z 18 10 ∧ LowEq (evolve z 10) (early a b c) 3 :=
    by decide +kernel
  obtain ⟨a,b,c⟩ := ok u v w
  have r := Wheel.probe (w:=15) h.2 h.1.probe.1 a b c
  have e := q u v w (sample x)
  rw [show 21=11+10 by decide,Ruler.add]
  intro i hi
  exact (Quick.reveal r 10 i (Nat.lt_of_lt_of_le hi e.1)).trans (e.2.read i hi)

theorem Ready.early (h : Ready x u v w n) :
    let z := frame x 21
    z (-17)=w ∧ z (-16)=mid u v ∧ z (-15)= !u := by
  have t := window h
  have r : ∀ a b c : Bool, (Panel.early a b c).testBit 0=c ∧
      (Panel.early a b c).testBit 1=mid a b ∧ (Panel.early a b c).testBit 2= !a :=
    by decide +kernel
  exact ⟨(t 0 (by decide)).trans (r _ _ _).1,(t 1 (by decide)).trans (r _ _ _).2.1,
    (t 2 (by decide)).trans (r _ _ _).2.2⟩

theorem Ready.write (h : Ready x u v w n) : frame x 22 (-17)=high u v w := by
  rw [show 22=21+1 by decide,Ruler.add,Rotor.tick,
    show (-17:Int)+1= -16 by decide,show (-17:Int)+2= -15 by decide,
    h.early.1,h.early.2.1,h.early.2.2]
  cases u <;> cases v <;> cases w <;> decide

theorem Ready.copy (h : Ready x u v w (n+8)) :
    frame x 517120 (-16)=frame x 21 (-16) ∧
    frame x 517120 (-17)=frame x 22 (-17) :=
  ⟨h.step.read.2.1.trans h.early.2.1.symm,h.step.read.2.2.trans h.write.symm⟩

theorem Ready.retain (h : Ready x u v w (n+8))
    (e : ∀ j≥(-15:Int), y j=frame x 21 j) :
    Ready (frame y 517099) (!u) (y (-16)) (frame y 1 (-17)) n := by
  let b := mid u (y (-16))
  let z := replace x u b (y (-17))
  have a : Ready z u b (y (-17)) (n+8) := h.set ..
  have fixed (j : Int) (lo : -15≤j) : z j=x j := by
    unfold z
    by_cases t : j= -12
    · rw [t,replace,if_pos rfl,h.read.1]
    rw [replace,if_neg t,if_neg (by omega),if_neg (by omega)]
  have q : mid u b=y (-16) := (show ∀ l r : Bool, mid l (mid l r)=r by decide) _ _
  have eq (j : Int) (lo : -17≤j) : y j=frame z 21 j := by
    by_cases t : j= -17
    · rw [t,a.early.1]
    by_cases f : j= -16
    · rw [f,a.early.2.1,q]
    rw [e _ (by omega),Ruler.same fixed _ _ (by omega)]
  have out : frame y 1 (-17)=high u b (y (-17)) := by
    rw [Ruler.same eq _ _ (by decide),←Ruler.add]
    exact a.write
  have r := a.step
  rw [show 517120=21+517099 by decide,Ruler.add,q,←out] at r
  exact r.same (Ruler.same eq _)

theorem Ready.intervene (h : Ready x u v w (n+8)) :
    let z := flip (frame x 21) (-16)
    let b := frame z 1 (-17)
    Ready (frame z 517099) (!u) (!(mid u v)) b n ∧
    (b≠frame x 22 (-17) ↔ u=true) ∧
    (frame z 517099 (-17)≠frame x 517120 (-17) ↔ u=true) := by
  let z := flip (frame x 21) (-16)
  have q := h.retain (y:=z) (fun _ lo => if_neg (by omega))
  have m : z (-16)= !(mid u v) := by rw [show z=flip _ _ by rfl,flip,if_pos rfl,h.early.2.1]
  have r : frame z 1 (-17)≠frame x 22 (-17) ↔ u=true := by
    rw [Rotor.tick,show (-17:Int)+1= -16 by decide,show (-17:Int)+2= -15 by decide,
      m,h.write,show z (-17)=w from (if_neg (by decide)).trans h.early.1,
      show z (-15)= !u from (if_neg (by decide)).trans h.early.2.2]
    cases u <;> cases v <;> cases w <;> decide
  rw [m] at q
  exact ⟨q,r,by rw [q.read.2.2,h.copy.2];exact r⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Panel
