import Rule30.TwoFiveRearmRun

/-! The selected opening has the same arithmetic as an ordinary
transfer. Changing the guarded input changes no ray below the
subsequent borrow, so a further program can occupy that region. -/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor.Front (Fits shift)
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Direction (prepared strike Timer gateWord)
open Ruler (frame)

def opening (n : Nat) := 43+129280*n
def inlet (x : Row) (n : Nat) := frame x (opening n)
def duration (n k : Nat) := opening n+(5930+8*k)

def twin (x : Row) (n k : Nat) : Row := fun j =>
  if j<184 then inlet x n j
  else Direction.loadCount (Transfer.scale k*(x (pin n)).toNat) false true false j

variable {x y : Row} {n k : Nat}

theorem Armed.enter (h : Armed x n) :
    Fits (frame (inlet x n) 5910) 184 20 (gateWord false true false (!x (pin n))) := by
  have f := h.gate (Nat.le_refl _)
  rwa [hit,decide_eq_true rfl,Bool.and_true,strike,Ruler.add _ (129280*n),
    ←Ruler.add _ 43] at f

theorem Armed.shared (h : Armed x n) (g : Armed y n) (e : ∀ i<pin n, x i=y i)
    (j : Int) (hi : j<184) :
    frame (inlet x n) 5910 j=frame (inlet y n) 5910 j := by
  have same : blank x=blank y := by
    funext i
    unfold blank
    split
    · exact light_cone (fun u _ top => e _ (by unfold pin stop;omega))
    rfl
  rw [inlet,inlet,opening,Ruler.add,Ruler.add y,
    ←Ruler.add (frame x 43),←Ruler.add (frame y 43),
    show 129280*n+5910=129280*n+5909+1 by omega,Ruler.add (frame x 43) _ 1,Ruler.add (frame y 43) _ 1]
  apply light_cone
  intro i _ top
  rw [h.quiet _ (by unfold strike;omega) _ (by omega),
    g.quiet _ (by unfold strike;omega) _ (by omega),same]

theorem Armed.lowerOutput (h : Armed x n) (g : Armed y n)
    (e : ∀ i<pin n, x i=y i) (j : Int) (hi : j<Transfer.floorRay k) :
    frame x (duration n k) j=frame y (duration n k) j := by
  rw [duration,show 5930+8*k=5910+12+(8+8*k) by omega,
    Ruler.add x,Ruler.add y,Ruler.add _ (5910+12),Ruler.add (frame y _),
    Ruler.add _ 5910,Ruler.add (frame y _) 5910]
  apply light_cone
  intro i _ top
  exact Transfer.clean h.enter g.enter (h.shared g e) 12 (by decide) i
    (by unfold Transfer.floorRay at hi;omega)

theorem twin.timer (x : Row) (n k : Nat) :
    Timer (twin x n k) (Transfer.scale k*(x (pin n)).toNat) false true false :=
  Timer.load _ _ _ _ _

theorem Armed.twinStart (h : Armed x n) (k : Nat) (t : Nat) (ht : t<5910)
    (i : Int) (hi : i<201) : frame (inlet x n) t i=frame (twin x n k) t i := by
  let y := frame (blank x) (129280*n)
  have eq (i : Int) (lo : 184≤i) : y i=prepared false true false i :=
    (Ruler.same h.standard (129280*n) _ lo).trans (prepared.returns _ _ _ _ _ lo)
  have e := prepared.edge false true false
  have a (i : Int) (hi : -1≤i) : shift y 201 i=shift (prepared false true false) 201 i :=
    eq _ (by omega)
  have f : Rightmost (shift y 201) (Rotor.Front.Pair.Compass.stock 820) (-1) :=
    ⟨by rw [a _ (by decide)];exact e.1,fun i hi => (a i (by omega)).trans (e.2 _ hi)⟩
  have ordinary (s : Nat) (hs : s<5910) (j : Int) (hj : j<201) :
      frame (inlet x n) s j=frame y s j := by
    unfold inlet opening y
    rw [Ruler.add,←Ruler.add (frame x 43),←Ruler.add (blank x),
      h.quiet _ (by unfold strike;omega) _ hj]
  have low (j : Int) (hj : j<201) : twin x n k j=y j := by
    by_cases u : j<184
    · have z := ordinary 0 (by decide) j hj
      rwa [Ruler.origin,Ruler.origin,←show twin x n k j=inlet x n j from if_pos u] at z
    exact ((twin.timer x n k).2 _ (by omega) hj).trans (eq _ (by omega)).symm
  exact (ordinary t ht i hi).trans
    ((twin.timer x n k).1.sameLower f low t (by unfold Direction.count;omega) i hi).symm

private theorem agree {u v : Row} {b : Bool}
    (a : Fits u 184 20 (gateWord false true false b))
    (g : Fits v 184 20 (gateWord false true false b))
    (same : ∀ i<184, u i=v i) (i : Int) (hi : i<186) :
    frame u 12 i=frame v 12 i := by
  let w : Row := fun j => if j<184 then u j
    else (gateWord false true false (!b)).testBit (j-184).toNat
  have first : Packet.Has w 184 20 (gateWord false true false (!b)) := by
    intro j _
    rw [show w (184+j)=_ from (if_neg (by omega : ¬(184:Int)+j<184)),
      show ((184:Int)+j-184).toNat=j by omega]
  have other (z : Row) (e : Fits z 184 20 (gateWord false true false b))
      (lo : ∀ j<184, u j=z j) : frame (FromRay.change w 1 200) 11 i=frame z 12 i := by
    apply Joint.Collision.swap first _ (fun j hj => (if_pos hj).trans (lo j hj)) i hi
    rw [Bool.not_not]
    exact fun j h => (e j h).symm
  exact (other u a (fun _ _ => rfl)).symm.trans (other v g same)

theorem Armed.twinEnd (h : Armed x n) (k : Nat) (i : Int) (hi : i<186) :
    frame (inlet x n) 5922 i=frame (twin x n k) 5922 i := by
  have low (j : Int) (hj : j<184) :
      frame (inlet x n) 5910 j=frame (twin x n k) 5910 j := by
    rw [show 5910=5909+1 by decide,Ruler.add,Ruler.add]
    apply light_cone
    exact fun r _ top => h.twinStart k _ (by decide) r (by omega)
  have g := Transfer.entrance (twin.timer x n k)
  have eq : decide (Transfer.scale k*(x (pin n)).toNat=0)=(!x (pin n)) := by
    cases x (pin n)
    · simp
    simp [Nat.ne_of_gt (Transfer.scale.pos _)]
  rw [eq] at g
  rw [show 5922=5910+12 by decide,Ruler.add,Ruler.add]
  exact agree h.enter g low _ hi

end Rule30.Two.Feedback.Five.Rearm
