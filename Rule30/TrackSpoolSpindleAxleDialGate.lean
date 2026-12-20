import Rule30.TrackSpoolSpindleAxleDialCertificate

/-!
The same writable site selects either continuation on every incoming
trit. The western tape is exactly protected under a single intervention.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Packet (Has trit)
open Weighted (Q seam)
open HiddenTile.Cascade (set)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

structure Seat (x : Row) (j : Int) (d : Bool) (q : Q) : Prop where
  stable : Stable x j
  operand : Has x j 362 (word d)
  reg : Has x (j+362) 16 (trit.state q)

def Result (x y : Row) (j : Int) (q : Q) :=
  Below y x j ∧ Has y j 16 (trit.state q)

def site (j : Int) := j+113
def revised (x : Row) (j : Int) (b : Bool) :=
  set (frame x 172) (site j) b

variable {x y : Row} {j : Int} {d : Bool} {q : Q} {r : Fin 3}

theorem Seat.start (h : Seat x j d q) (l : Has x (j-24) 24 (seam r)) :
    Has x (j-24) 402 (seed r d q) := join l (h.operand.append h.reg)

theorem Seat.normal (h : Seat x j d q) :
    Result x (frame x 240) j (swap d q) := by
  obtain ⟨r,l⟩ := h.stable.2
  exact pass h.stable l (h.start l) (plain r d q)

theorem Seat.middle (h : Seat x j d q) (l : Has x (j-24) 24 (seam r)) :
    Below (frame x 168) x j ∧
    Has (frame x 172) (j-24) ((at171 r d q).1-2) (at172 r d q) := by
  obtain ⟨w,e⟩ := pass h.stable l (h.start l) (first r d q)
  have a : Has (frame x 168) (j-24) 24 (seam r) :=
    fun i p => (l i p).trans (w _ (by omega)).symm
  have f := (last r d q).1
  have u : Has (frame (frame x 168) 3) (j-24) (at171 r d q).1 (at171 r d q).2 :=
    clip (join a e) 1 (Nat.lt_of_lt_of_le (by decide : 0<140) f)
  refine ⟨w,?_⟩
  rw [show 172=168+(3+1) by rfl,Ruler.add,Ruler.add]
  exact advance u 1 (by omega)

theorem Seat.read (h : Seat x j d q) : frame x 172 (site j)=d := by
  obtain ⟨r,l⟩ := h.stable.2
  have z := (h.middle l).2 137 (by have := (last r d q).1;omega)
  rw [show j-24+↑(137:Nat)=site j by unfold site;omega] at z
  exact z.symm.trans (last r d q).2.1

theorem Seat.progress (h : Seat x j d q) (l : Has x (j-24) 24 (seam r)) :
    let y := frame (revised x j (!d)) 8
    Below y x j ∧ Has y (j-24) (at180 r d q (!d)).1 (at180 r d q (!d)).2 := by
  let y := frame (revised x j (!d)) 8
  obtain ⟨w,e⟩ := h.middle l
  have u : Has (revised x j (!d)) (j-24) ((at171 r d q).1-2)
      (HiddenTile.Cascade.change (at172 r d q) 137 (!d)) := by
    have t := HiddenTile.Cascade.edit (x:=frame x 172) (j:=j-24)
      (p:=at172 r d q) (k:=(at171 r d q).1-2) (fun i p => (e i p).symm) 137 (!d)
    rw [show j-24+↑(137:Nat)=site j by unfold site;omega] at t
    exact fun i p => (t i p).symm
  have d1 := (last r d q).1
  have d2 := (last r d q).2.2
  have z : Has y (j-24) (at180 r d q (!d)).1 (at180 r d q (!d)).2 := by
    unfold y
    rw [show 8=2+6 by rfl,Ruler.add]
    exact clip (advance (b:=(at171 r d q).1-6) u 2 (by omega)) 2
      (Nat.lt_of_lt_of_le (by decide : 0<24) d2.1)
  refine ⟨?_,z⟩
  have g := z.replace d2.1 d2.2.1
  intro i a
  by_cases b : i<j-24
  · have c : y i=frame (frame x 172) 8 i := by
      apply light_cone
      intro p _ r
      exact if_neg (by unfold site;omega)
    change y i = x i
    rw [c,←Ruler.add,show 172+8=168+12 by rfl,Ruler.add]
    exact ((h.stable.keep w).1 i b).trans (w _ a)
  have t := (g (i-(j-24)).toNat (by omega)).symm.trans (l _ (by omega))
  rwa [show j-24+↑(i-(j-24)).toNat=i by omega] at t

theorem Seat.changed (h : Seat x j d q) :
    Result x (frame (revised x j (!d)) 68) j (swap (!d) q) := by
  obtain ⟨r,l⟩ := h.stable.2
  obtain ⟨w,e⟩ := h.progress l
  have d2 := (last r d q).2.2
  have z := pass (h.stable.keep w) (e.replace d2.1 d2.2.1) e d2.2.2
  rw [show 68=8+60 by rfl,Ruler.add]
  exact ⟨z.1.trans w,z.2⟩

theorem Seat.write (h : Seat x j d q) (b : Bool) :
    Result x (frame (revised x j b) 68) j (swap b q) := by
  by_cases l : b=d
  · subst b
    have same : revised x j d=frame x 172 := by
      funext i
      by_cases u : i=site j
      · rw [revised,HiddenTile.Cascade.set,if_pos u,u,h.read]
      exact if_neg u
    rw [same,←Ruler.add]
    exact h.normal
  rw [show b=(!d) by cases b <;> cases d <;> simp_all]
  exact h.changed

end Rule30.TrackSpool.Spindle.Axle.Dial
