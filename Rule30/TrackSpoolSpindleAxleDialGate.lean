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

structure Seat (x : Row) (j : Int) (u d : Bool) (q : Q) : Prop where
  stable : Stable x j
  operand : Has x j 362 (word u d)
  reg : Has x (j+362) 16 (trit.state q)

def Result (x y : Row) (j : Int) (q : Q) :=
  Below y x j ∧ Has y j 16 (trit.state q)

def site (j : Int) := j+113
def revised (x : Row) (j : Int) (u b : Bool) (q : Q) :=
  set (frame x (age u)) (site j) (pin u b q)

variable {x y : Row} {j : Int} {u d : Bool} {q : Q} {r : Fin 3}

theorem Seat.start (h : Seat x j u d q) (l : Has x (j-24) 24 (seam r)) :
    Has x (j-24) 402 (seed r u d q) := join l (h.operand.append h.reg)

theorem Seat.normal (h : Seat x j u d q) :
    Result x (frame x 240) j (turn u d q) := by
  obtain ⟨r,l⟩ := h.stable.2
  exact pass h.stable l (h.start l) (plain r u d q)

theorem Seat.literal (h : Seat x j u d q) : x (j+↑(origin u))=d := by
  exact (h.operand (origin u) (by cases u <;> decide)).symm.trans (usable 0 u d).2.2

theorem Seat.kept (h : Seat x j true d q) : frame x 168 (site j)=d := by
  obtain ⟨r,l⟩ := h.stable.2
  have v := (pass h.stable l (h.start l) (first r true d q)).2
  exact (v 113 (stored d q).1).symm.trans (stored d q).2

theorem Seat.middle (h : Seat x j u d q) (l : Has x (j-24) 24 (seam r)) :
    Below (frame x 168) x j ∧
    Has (frame x (age u)) (j-24) ((at171 r u d q).1-2*gap u) (shown r u d q) := by
  obtain ⟨w,e⟩ := pass h.stable l (h.start l) (first r u d q)
  have a : Has (frame x 168) (j-24) 24 (seam r) :=
    fun i p => (l i p).trans (w _ (by omega)).symm
  have f := (last r u d q).1
  have v : Has (frame (frame x 168) 3) (j-24) (at171 r u d q).1 (at171 r u d q).2 :=
    clip (join a e) 1 (Nat.lt_of_lt_of_le (by decide : 0<142) f)
  refine ⟨w,?_⟩
  rw [show age u=168+(3+gap u) by unfold age;omega,Ruler.add,Ruler.add]
  have l' : gap u≤2 := by cases u <;> decide
  exact advance v (gap u) (by omega)

theorem Seat.read (h : Seat x j u d q) : frame x (age u) (site j)=pin u d q := by
  obtain ⟨r,l⟩ := h.stable.2
  have l' : gap u≤2 := by cases u <;> decide
  have z := (h.middle l).2 137 (by have := (last r u d q).1;omega)
  rw [show j-24+↑(137:Nat)=site j by unfold site;omega] at z
  exact z.symm.trans (last r u d q).2.1

theorem Seat.progress (h : Seat x j u d q) (l : Has x (j-24) 24 (seam r)) :
    let y := frame (revised x j u (!d) q) (9-gap u)
    Below y x j ∧ Has y (j-24) (at180 r u d q).1 (at180 r u d q).2 := by
  let y := frame (revised x j u (!d) q) (9-gap u)
  obtain ⟨w,e⟩ := h.middle l
  have v : Has (revised x j u (!d) q) (j-24) ((at171 r u d q).1-2*gap u)
      (HiddenTile.Cascade.change (shown r u d q) 137 (pin u (!d) q)) := by
    have t := HiddenTile.Cascade.edit (x:=frame x (age u)) (j:=j-24)
      (p:=shown r u d q) (k:=(at171 r u d q).1-2*gap u) (fun i p => (e i p).symm) 137 (pin u (!d) q)
    rw [show j-24+↑(137:Nat)=site j by unfold site;omega] at t
    exact fun i p => (t i p).symm
  have l' : gap u≤2 := by cases u <;> decide
  have d1 := (last r u d q).1
  have d2 := (last r u d q).2.2
  have z : Has y (j-24) (at180 r u d q).1 (at180 r u d q).2 := by
    unfold y
    rw [show 9-gap u=3-gap u+6 by omega,Ruler.add]
    exact clip (advance (b:=(at171 r u d q).1-6) v (3-gap u) (by omega)) 2
      (Nat.lt_of_lt_of_le (by decide : 0<24) d2.1)
  refine ⟨?_,z⟩
  have g := z.replace d2.1 d2.2.1
  intro i a
  by_cases b : i<j-24
  · have c : y i=frame (frame x (age u)) (9-gap u) i := by
      apply light_cone
      intro p _ r
      exact if_neg (by unfold site;omega)
    change y i = x i
    rw [c,←Ruler.add,show age u+(9-gap u)=168+12 by unfold age;omega,Ruler.add]
    exact ((h.stable.keep w).1 i b).trans (w _ a)
  have t := (g (i-(j-24)).toNat (by omega)).symm.trans (l _ (by omega))
  rwa [show j-24+↑(i-(j-24)).toNat=i by omega] at t

theorem Seat.changed (h : Seat x j u d q) :
    Result x (frame (revised x j u (!d) q) (rest u)) j (turn u (!d) q) := by
  obtain ⟨r,l⟩ := h.stable.2
  obtain ⟨w,e⟩ := h.progress l
  have d2 := (last r u d q).2.2
  have z := pass (h.stable.keep w) (e.replace d2.1 d2.2.1) e d2.2.2
  rw [show rest u=9-gap u+60 by cases u <;> decide,Ruler.add]
  exact ⟨z.1.trans w,z.2⟩

theorem Seat.write (h : Seat x j u d q) (b : Bool) :
    Result x (frame (revised x j u b q) (rest u)) j (turn u b q) := by
  by_cases l : b=d
  · subst b
    have same : revised x j u d q=frame x (age u) := by
      funext i
      by_cases u : i=site j
      · rw [revised,HiddenTile.Cascade.set,if_pos u,u,h.read]
      exact if_neg u
    rw [same,←Ruler.add,show age u+rest u=240 by cases u <;> decide]
    exact h.normal
  rw [show b=(!d) by cases b <;> cases d <;> simp_all]
  exact h.changed

end Rule30.TrackSpool.Spindle.Axle.Dial
