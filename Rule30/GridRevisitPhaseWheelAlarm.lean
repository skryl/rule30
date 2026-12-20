import Rule30.GridRevisitPhaseWheelCycle

/-!
The probe tests state one and resynchronizes both pulse phases.
The last raw bit drives the same fixed all-time detector.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel
open HiddenFollow.Phase (Cold place cold untouched)
open HiddenTile.Restart (under Past base)
open HiddenTile.Register (detector)
open HiddenFollow.Phase.Bridge (Arrival)
open Ruler (frame)

def origin (D n : Nat) := Dock.port D+2018+935*↑n
def signal (i : Fin 4) := decide (i=1)
def shutter (D : Nat) := under (Dock.tone 95) (Dock.port D) 5227 (Dock.terminal D)
def endplate (D : Nat) := place (shutter D) (Dock.port D+1703) 4 (Fold.program true [])
def receiver (D n : Nat) :=
  circuit (origin D n) n (placePart .probe (origin D 0) (endplate D))
def limit (D n : Nat) := base (HiddenTile.Turn.extent (Dock.size D) 78)-4*↑(2647*n+6106:Nat)

variable {z : Row} {D n t : Nat} {i : Fin 4}

private theorem exitgate (h : Edge z (Dock.port D+1703) .b (Part.probe.send i))
    (w : ∀r,r<Dock.port D+1703 → z r=endplate D r) :
    run z 514 (Dock.port D+1542)=signal i ∧
    (∀r,r<Dock.port D → run z 5227 r=Dock.terminal D r) ∧
    run z 5227 (Dock.port D)=(!signal i) := by
  have u : Cold z (Dock.port D+1703) 4 (Fold.program true []) :=
    (cold (shutter D) (Dock.port D+1703) 4 _).congr (fun r l => (w r l).symm)
  have a := h.go u
  have e := (by decide +kernel : ∀i,
    HiddenFollow.Phase.finish (Lane.b.state (Part.probe.send i)) (Fold.program true [])=.low ∧
    Lane.b.offset (Part.probe.send i)+
      HiddenFollow.Phase.elapsed (Lane.b.state (Part.probe.send i)) (Fold.program true [])=
      5227+34*(!signal i).toNat) i
  have s : Dock.port D+1703-↑(HiddenFollow.Phase.distance (Fold.program true []))=
      Dock.port D-↑(5227:Nat) := by
    rw [show HiddenFollow.Phase.distance (Fold.program true [])=6930 by decide]
    omega
  rw [e.1,e.2,s,show Lane.b.phase+13*(Fold.program true []).length=95 by decide] at a
  have r : ∀r,r<Dock.port D-↑(5227:Nat) → z r=shutter D r := by
    intro r l
    rw [w _ (by omega),endplate,untouched _ _ _ _ _ (.inl (by omega))]
  refine ⟨?_,Dock.restore r (fun k l => a.1 k (by omega)),?_⟩
  · rw [Fold.program] at u
    have v := Fold.pick _ ((u.wait h.1).rephase h.2.2) h.2.1
    have b := v.1.raw
    have g := (by decide +kernel : ∀i,
      Lane.b.offset (Part.probe.send i)+(HiddenFollow.Phase.Tap.start (Lane.b.state
        (Part.probe.send i))+1)=514 ∧
      HiddenFollow.Phase.Tap.value (Lane.b.state (Part.probe.send i))=signal i) i
    rw [←Ruler.add,g.1,g.2,frame,
      show Dock.port D+1703-1194+519+↑(514:Nat)=Dock.port D+1542 by omega] at b
    exact b
  cases p : signal i
  · obtain ⟨q,b,v⟩ := (a.1 5227 (by rw [p];decide)).small
    have g := b 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,frame,Int.sub_add_cancel] at g
    rw [g]
    exact (by decide : ∀q : Fin 4,HiddenFollow.Phase.eff q.val=HiddenFollow.Phase.pair
      (95+5227) → q.val.testBit 0=true) q v
  have g := a.2.1 0 (by decide)
  rw [p,show 5227+34*(!true).toNat=5227 by rfl,Int.natCast_zero,Int.add_zero,
    frame,Int.sub_add_cancel] at g
  exact g

theorem reports (h : Edge z (origin D n) .a i)
    (w : ∀r,r<origin D n → z r=receiver D n r) :
    run z (2647*n+1393) (Dock.port D+1542)=signal (advance i n) ∧
    (∀r,r<Dock.port D → run z (2647*n+6106) r=Dock.terminal D r) ∧
    run z (2647*n+6106) (Dock.port D)=(!signal (advance i n)) := by
  unfold receiver at w
  obtain ⟨a,b⟩ := many n h w
  rw [show origin D n-935*↑n=origin D 0 by unfold origin;omega] at a b
  obtain ⟨c,d⟩ := pass (a:=.probe) a b
  rw [show Part.probe.port (origin D 0)=Dock.port D+1703 by
    simp only [Part.port,Part.cost,origin];omega] at c d
  have g := exitgate c d
  simp only [←run_add,Nat.add_assoc] at g
  exact g

theorem detect (q : 2647*n+6106+t=D) (h : Edge (run z t) (origin D n) .a i)
    (w : ∀r,r<origin D n → run z t r=receiver D n r) (s : Nat) :
    detector.fires (run z s) ↔ s=Dock.date D ∧ advance i n=1 := by
  obtain ⟨_,a,b⟩ := reports h w
  rw [←run_add,show t+(2647*n+6106)=D by omega] at a b
  rw [Sentry.reached (k:=0) (Nat.zero_le _) a,Nat.sub_zero,b]
  simp [signal]

theorem exterior (D n : Nat) : Past (receiver D n) (limit D n) := by
  let b := base (HiddenTile.Turn.extent (Dock.size D) 78)
  have p : b≤Dock.port D := by
    unfold b base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port HiddenTile.Buffer.center
    omega
  have y : Past (Dock.terminal D) b := HiddenTile.Turn.west (Dock.size D) [Dock.invert]
  have e : Past (endplate D) (b-4*↑(5227:Nat)) := by
    intro r h
    rw [endplate,untouched _ _ _ _ _ (.inl (by
      rw [show HiddenFollow.Phase.distance (Fold.program true [])=6930 by decide];omega))]
    exact y.underneath p _ _ r h
  have g := placePart_finite (a:=.probe) (j:=origin D 0) e (by
    simp only [origin,Part.port,Part.cost];omega)
  have l := finite (j:=origin D n) n g (by simp only [origin,Part.cost];omega)
  rw [show b-4*↑(5227:Nat)-4*↑Part.probe.cost-4*↑(2647*n:Nat)=limit D n by
    simp only [limit,b,Part.cost];omega] at l
  exact l

end Rule30.Grid.Revisit.PhaseCounter.Wheel
