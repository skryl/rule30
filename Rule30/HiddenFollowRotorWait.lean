import Rule30.HiddenFollowRotorGate

/-!
The register can cycle until an externally unobserved arrival at an
arbitrary time. A high pulse on ray 837 is enough. Its leading edge
reaches the internal bit of the regular 34-tick motion, with the full
western alarm path still intact.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Gate
open HiddenTile
open Fir (view)
open TagRelay.Sixteen
open Ruler (frame)
open Bridge (Arrival)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)

def Stock (x : Row) := Strip x 0 837 (body false 24) ∧ Tap.Supply x 0 37

def Quiet (x : Row) (t : Nat) := Stock x ∧ ∀i<t,Border (frame x i) 837 (24+i)

def Hit (x : Row) (t : Nat) := Stock x ∧ Arrival x 837 24 .high t

variable {x : Row} {t : Nat}

theorem Quiet.clock (h : Quiet x t) {i : Nat} (l : i≤t) :
    Strip (frame x i) 0 837 (body false (24+i)) ∧ Tap.Supply (frame x i) 0 (37+i) := by
  have c : Cold x 837 24 [false] := ⟨h.1.1,trivial⟩
  have k (n : Nat) (r : n≤t) := c.wait (t:=n) (fun u w => h.2 u (by omega))
  refine ⟨(k i l).1,h.1.2.wait ?_ rfl⟩
  intro n r
  exact (exposed (k n (by omega)).1).rephase (by omega)

theorem Quiet.dark (h : Quiet x t) {i : Int} (l : i+16<0) (d : Bool) :
    ¬Mark (run x t) i d := by
  let n := (-i).toNat+t
  intro w
  refine Path.dark (i:=i-↑t) ((h.clock (Nat.le_refl _)).2 n)
    (by omega) (by rw [length];unfold n;omega) d ?_
  intro k v
  rw [frame,show i-↑t+↑k+↑t=i+↑k by omega]
  exact w k v

set_option maxRecDepth 8192
set_option exponentiation.threshold 2400

private theorem block {q : Nat} {m : Mem} (h : Strip x 0 837 q)
    (z : q.testBit 345=m.a ∧ q.testBit 347=m.b ∧ q.testBit 348=m.sel) :
    Raw x 0 m :=
  ⟨(h 345 (by decide)).trans z.1,(h 347 (by decide)).trans z.2.1,
   (h 348 (by decide)).trans z.2.2⟩

theorem Quiet.loop (h : Quiet x t) (n : Nat) (l : 34*(n+1)≤t) :
    Cycle (frame x (34*n)) 0 rest := by
  have e (k : Nat) (u : k≤34) :
      Strip (frame (frame x (34*n)) k) 0 837 (body false (24+k)) := by
    rw [←Ruler.add]
    have c := (h.clock (i:=34*n+k) (by omega)).1
    rwa [body,show (24+(34*n+k))%34=(24+k)%34 by omega] at c
  have v := e 34 (by decide)
  rw [show body false (24+34)=rest.deck from silent.symm] at v
  refine ⟨?_,?_,?_,?_,reading v⟩
  · have z := e 0 (by decide)
    rw [Ruler.origin,show body false (24+0)=rest.deck from silent.symm] at z
    exact (reading z).raw
  · exact block (e 6 (by decide)) (by decide +kernel)
  · exact block (e 22 (by decide)) (by decide +kernel)
  · exact block (e 31 (by decide)) (by decide +kernel)

theorem extraction (h : State.high.On x 837) (f : Strip x 0 837 (body false 30)) :
    Strip (frame x 374) 0 407 head := by
  have a : Packet.Has x 0 (span false) (body false State.high.phase) :=
    fun i l => (f i l).symm
  have b : Packet.Has x (0+↑(span false)) State.high.width State.high.code :=
    fun i l => (h i l).symm
  have z := (Ending.begin (a.append b)).advance enter
  exact fun i l => (z.1 i l).symm

theorem Hit.quiet (h : Hit x t) : Quiet x t := ⟨h.1,h.2.1⟩

theorem Hit.high (h : Hit x t) : Arrival x (-1194) 50 .high (t+1538) := by
  have c : Cold x 837 24 [false,true] := ⟨h.1.1,h.1.2.head,trivial⟩
  exact h.2.go c

theorem Hit.contact (h : Hit x t) : Input (run x (t+374)) (-1194+↑(t+374:Nat)) := by
  have e := h.quiet.clock (Nat.le_refl _)
  have b := h.2.2.2
  change (24+t)%34=30%34 at b
  have u := e.1
  rw [body,b] at u
  have g := extraction h.2.2.1 u
  rw [←Ruler.add] at g
  have q : Cold x 837 24 [false] := ⟨h.1.1,trivial⟩
  have p : Arrival x 0 37 .base (t+641) := h.2.go q
  have w := h.1.2.wait (t:=t+374) (q:=417) (fun i l => p.1 i (by omega)) (by omega)
  exact Ready.physical (t:=t+374) (j:=-1194)
    ⟨Pace.join w.head g (parts true 417).1,w.tail⟩

end Rule30.HiddenFollow.Phase.Rotor.Gate
