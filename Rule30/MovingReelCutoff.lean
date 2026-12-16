import Rule30.MovingReelSignature

/-! A finite western program. The last 947 sites after the final
return reproduce a prefix of a blank instruction. The rest form a
stationary alternating wall with the sensor at its rightmost high. -/
namespace Rule30.MovingReel
open Routing.Op (LeftEq Pins readied)

def wall : Row := fun i => decide (i%2=0)
def endTape : Row := fun i => if i≤ -948 then wall i else plate clearStep (fun _ => false) i
def cutoff (n : Nat) := release n+9
def settled (n : Nat) := 103081+period*cutoff n

def assemble (p : Program) (k : Nat) : Nat → Row
  | 0 => endTape
  | m+1 => plate (p k) (assemble p (k+1) m)

def finiteSeed (a b c d e : Bool) (n : Nat) :=
  seedRow a b c d e (assemble (delay n) 0 (cutoff n))

variable {x : Row} {p : Program} {k m : Nat} {s : Register}

theorem endTape.same (g : p k=clearStep) : Pins endTape 947 (supply p k) := by
  intro i u l
  rw [endTape,if_neg (by omega),supply.load p k _ l,g]
  exact plate.same clearStep (x:=fun _ => false) (y:=supply p (k+1)) (n:=0)
    (by intro j b c;omega) i (by unfold period;omega) l

theorem assemble.same (g : p (k+m)=clearStep) :
    Pins (assemble p k m) (period*m+947) (supply p k) := by
  induction m generalizing k with
  | zero => exact endTape.same g
  | succ m ih =>
    rw [show k+(m+1)=k+1+m by omega] at g
    intro i u l
    rw [assemble,supply.load p k _ l]
    exact plate.same _ (ih (k:=k+1) g) i (by unfold period at *;omega) l

theorem assemble.start (p : Program) (n : Nat) :
    (device false).Present (assemble p 0 (cutoff n)) := by
  rw [show cutoff n=release n+8+1 by rfl,assemble]
  exact (readied (y:=promote.load (route (p 0) (assemble p 1 (release n+8))))
    (device.safe false) (fun _ _ => rfl)).1

theorem assemble.endRow (g : LeftEq x (assemble p k m)) (r : s.placed x) :
    LeftEq (run x (period*m)) endTape := by
  induction m generalizing x k s with
  | zero => exact g
  | succ m ih =>
    have q : Prepared x (assemble p (k+1) m) s (p k) := ⟨g,r⟩
    rw [show period*(m+1)=period+period*m by unfold period;omega,run_add]
    exact ih q.returns.1 q.returns.2

theorem finiteSeed.start (a b c d e : Bool) (n : Nat) :
    let u := station (finiteSeed a b c d e n)
    LeftEq u (assemble (delay n) 0 (cutoff n)) ∧ (initial a b c d e).placed u :=
  seedRow.starts a b c d e _ (assemble.start _ _)

theorem finiteSeed.pin (a b c d e : Bool) (n : Nat) :
    let x := finiteSeed a b c d e n
    let s := initial a b c d e
    run x 103081 (-47572)=s.c ∧ run x 103081 (-47571)=(!s.b) ∧
      run x 103081 (-47570)=(!s.a) ∧ run x 103095 (-47578)=s.answer := by
  obtain ⟨r,q⟩ := finiteSeed.start a b c d e n
  have h : Prepared (station (finiteSeed a b c d e n))
      (assemble (delay n) 1 (release n+8)) (initial a b c d e) (delay n 0) := ⟨r,q⟩
  obtain ⟨u,v,w⟩ := Register.cells h.data
  have t := h.result.1
  unfold station at t
  rw [Recurrent.translate,←run_add] at t
  exact ⟨u,v,w,t⟩

theorem finiteSeed.finish (a b c d e : Bool) (n : Nat) :
    ∀ i≤(-48520:Int),run (finiteSeed a b c d e n) (settled n) i=wall i := by
  obtain ⟨g,r⟩ := finiteSeed.start a b c d e n
  intro i l
  have w := assemble.endRow g r (i+47572) (by omega)
  unfold station at w
  rw [Recurrent.translate,←run_add,endTape,if_pos (by omega),
    show i+47572-47572=i by omega] at w
  exact w.trans (by unfold wall;rw [show (i+47572)%2=i%2 by omega])

end Rule30.MovingReel
