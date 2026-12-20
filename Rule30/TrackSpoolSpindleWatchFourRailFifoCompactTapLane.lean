import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapStock

/-!
Append the infinite controller to a genuine selected Reel lane. At
any high-phase payload position containing one, the generated Z site
may be changed. The remaining serialization uses its changed value.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
open Ruler (frame)
open StripPlan (Part)
open Pass (Letter select)
open Burst (odd)
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

def Lane (x : Row) (j : Int) (P : Word) (i k r : Nat) (b : Bool) (u : List Reel.Op) (n : Nat)
    (endStock : Suffix := extension) :=
  Letter x j (select i k b) ∧ Loaded x j (Reel.codes P i k r u) n endStock
def Written (x : Row) (j : Int) (b : Bool) (v : Word) (u : List Reel.Op) (n : Nat)
    (endStock : Suffix := extension) :=
  Burst.Z x j (some true) (some b) true ∧
  Loaded x j (Burst.r (some true) true true::(Burst.body true true v++Reel.program true u)) n endStock
def Tail (x : Row) (j : Int) (b : Bool) (u : List Reel.Op) (n : Nat)
    (endStock : Suffix := extension) :=
  X x j (!b) ∧ Loaded x j (Reel.program true u) n endStock

variable {endStock : Suffix} {x : Row} {j : Int} {i r k n : Nat} {P v : Word} {b : Bool} {u : List Reel.Op}

theorem Lane.original (h : Lane x j P i k r b u n endStock) : Reel.Lane x j P i k r b u :=
  ⟨h.1,h.2.first⟩

theorem Lane.step (h : Lane x j P i k (r+1) b u n endStock) :
    Lane (frame x 14) (j-24) P i (k+1) r b u n endStock := by
  refine ⟨h.original.step.1,?_⟩
  have s := h.2
  rw [Reel.tail] at s
  exact s.next (by intro t l;change t+24<2*14 at l;exact h.1.clear t (by omega))

theorem Lane.run (h : Lane x j P i 0 r b u n endStock) (l : k≤r) :
    Lane (frame x (14*k)) (axis j k) P i k (r-k) b u n endStock := by
  induction k with
  | zero => simpa [axis,Ruler.origin] using h
  | succ k ih =>
    have a := ih (by omega)
    rw [show r-k=r-(k+1)+1 by omega] at a
    rw [Nat.mul_succ,Ruler.add,show axis j (k+1)=axis j k-24 by unfold axis;omega]
    exact a.step

theorem Lane.header (h : Lane x j P i 0 r b u n endStock) (l : 2^r∣i) (o : odd i r=true) :
    X (frame x (14*r)) (axis j r) b ∧ Loaded (frame x (14*r)) (axis j r)
      (Burst.program true true P++Reel.program true u) n endStock := by
  have z := h.run (Nat.le_refl r)
  rw [Nat.sub_self,Lane,Reel.codes,Burst.codes,Nat.add_zero,Pass.schedule,
    List.map_nil,List.nil_append,select,if_pos l,decide_eq_true l,o] at z
  exact z

theorem Lane.reach (h : Lane x j (P++true::v) i 0 r b u n endStock) (l : 2^r∣i)
    (o : odd i r=true) :
    Written (frame x (Reel.tick r P.length)) (Reel.site j r P.length) b v u n endStock := by
  refine ⟨(h.original.reach l o).1,?_⟩
  obtain ⟨a,g⟩ := h.header l o
  intro t
  have d := g t
  rw [Burst.program,Reel.append,Burst.body] at d
  simp only [List.append_assoc] at d
  obtain ⟨_,_,c,y⟩ := Burst.runPart (a:=some b) (c:=none) a d
  obtain ⟨p,z⟩ := Reel.body (a:=some b) c y
  simp only [Burst.parts,List.cons_append,List.nil_append] at z
  obtain ⟨f,e⟩ := Burst.issue (a:=some b) (c:=some true) p z
  have w := (f.consume e).2
  rw [Reel.tick,Reel.advance,Reel.site,Reel.start,
    show Reel.date (P.length+1)=24+Reel.date P.length by unfold Reel.date;omega,
    Ruler.add,Ruler.add,Ruler.add,Reel.next]
  rw [←Ruler.add,show Reel.line (axis j r-39) P.length-14-13=
      Reel.line (axis j r-39) P.length-27 by omega] at w
  rw [List.cons_append,List.append_assoc]
  exact w

theorem Written.base (h : Written x j b v u n endStock) : Reel.Waiting x j b v u := ⟨h.1,h.2.first⟩

theorem Written.edit (h : Written x j b v u n endStock) (d : Bool) :
    Written (Reel.change x j d) j d v u n endStock := by
  refine ⟨(h.base.edit d).1,?_⟩
  intro k i l
  rw [Reel.change,HiddenTile.Cascade.set,if_neg (by omega),h.2 k i l]

theorem Written.resume (h : Written x j b v u n endStock) :
    Tail (frame x (Reel.remaining v.length)) (Reel.rest j v.length) b u n endStock := by
  refine ⟨h.base.resume.1,?_⟩
  intro k
  have s := h.2 k
  rw [List.cons_append,List.append_assoc] at s
  obtain ⟨l,t⟩ := h.1.recover s
  rw [Reel.remaining,Ruler.add]
  exact (Reel.body (a:=some b) l t).2

theorem Tail.finish (h : Tail x j b u n endStock) :
    X (frame x (Reel.date u.length)) (Reel.line j u.length) (!b) ∧
      Loaded (frame x (Reel.date u.length)) (Reel.line j u.length) [] n endStock := by
  induction u generalizing x j with
  | nil =>
    simp only [List.length_nil,show Reel.date 0=0 by rfl,Ruler.origin,
      show Reel.line j 0=j by simp [Reel.line]]
    exact h
  | cons o u ih =>
    have g (k : Nat) := h.2 k
    simp only [Reel.program,List.flatMap_cons,List.append_assoc] at g
    have t (k : Nat) := Reel.action (a:=some b) (o:=o) h.1 (g k)
    rw [List.length_cons,show Reel.date (u.length+1)=24+Reel.date u.length by
      unfold Reel.date;omega,Ruler.add,Reel.next]
    exact ih ⟨(t 0).2.2.1,fun k => (t k).2.2.2⟩

theorem Tail.live (h : Tail x j b u n) :
    Live (frame x (Reel.date u.length+11)) (Reel.line j u.length-21) n 0 (code b) := by
  rw [Ruler.add]
  exact receive h.finish.1 h.finish.2

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
