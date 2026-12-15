import Rule30.TwoFeedbackQuadBoard

/-!
Split the two live packet bits between registers. The high bit grants
two units to X. The low bit grants one unit to Y. At every launch,
including terminal launches, one cell reports the two unbounded zero
tests six ticks apart.
-/
namespace Rule30.Two.Feedback.Coupled
open Quad Packet Plan.Packed Routing Routing.Op Stride Recurrent Recurrent.Line

def X (n : Nat) (l : Level) := n+2*(high l).toNat

def Y (h : Nat) (l : Level) := h+(low l).toNat

private def first (q : Instruction) (l : Level) :=
  join 1 19 (Quad.head q).bits (word (phase l))

private def count (l : Level) := [105,102,103,104][l.val]!

private def tape (q : Instruction) (l : Level) :=
  join 1 152 (prior 8) (evolve (first q l) 13)

private def slot (q : Instruction) (l : Level) :=
  6*q.2.toNat + if q.1 then l.val else 4+l.val/2

private def plan90 (q : Instruction) (l : Level) := Stride.parse [
    "11333333333333331333333333311",
    "333313333333333333333133333",
    "333333313133333333333333333",
    "333333131333333333333333333",
    "11333333333333331333331333133",
    "333333313133333333333333333",
    "11333333333333331313333333313",
    "333313333333333333333333133",
    "333333313133333333333333333",
    "333333131333333333333333333",
    "11333333333333331311333333333",
    "333333313133333333333333333"][slot q l]!

private def plan92 (q : Instruction) (l : Level) := Stride.parse [
    "11333333333333331333333333313",
    "333313333333333333333333333",
    "33333331313333333333333333311",
    "33333313133333333131333333333",
    "11333333333333331333331333333",
    "333333313333333333333333333",
    "11333333333333331313333333333",
    "33331333333333333333333313113",
    "333333313333333333333333333",
    "33333313133333333131333333333",
    "11333333333333331333333333331",
    "333333313333333333333333333"][slot q l]!

private def plan96 (q : Instruction) (l : Level) := Stride.parse [
    "1133333333333333133333333331313",
    "33331333333333333333313333333",
    "33333331313333333333333333333",
    "33333313133333333333333333333",
    "1133333333333333133333133313333",
    "33333331313333333333333333333",
    "1133333333333333131333333331333",
    "33331333333333333333333313333",
    "33333331313333333333333333333",
    "33333313133333333333333333333",
    "1133333333333333133333333333131",
    "33333331313333333333333333333"][slot q l]!

private theorem first_ok (q : Instruction) (l : Level) :
    checkSteps (evolve (first q l) 13) (count l) 121 (first q l) (Stride.parse "13333")=true := by
  obtain ⟨u,v⟩ := q
  decide +revert +kernel

private def Hit (q : Instruction) (l : Level) (t k : Nat) (p : List Bool) (b : Bool) :=
  let w := tape q l
  elapsed p=t ∧ checkSteps (evolve w t) (k+1) (152+count l) w p=true ∧
    (evolve w t).testBit k=b

set_option maxRecDepth 4000 in
set_option maxHeartbeats 7000000 in
private theorem checked (q : Instruction) (l : Level) (v : q.1=true ∨ low l=false) :
    Hit q l 77 134 (plan90 q l) (!q.2 && !high l) ∧
    Hit q l 79 73 (plan92 q l) (!q.2) ∧
    Hit q l 83 128 (plan96 q l) (q.1 && !low l) := by
  obtain ⟨u,w⟩ := q
  unfold Hit
  decide +revert +kernel

private theorem assembled {r y : Row} {q : Instruction} {l : Level}
    (a : At r (Quad.control q y) (phase l)) :
    Has (frame r 1) (-152) (152+count l) (tape q l) := by
  have s : LeftEq r ((Quad.head q).load (Line.clock 41 y)) := a.base
  obtain ⟨u,g⟩ := readied (safe_head q) s
  have shape : ∀ j, (Quad.head j).width=19 ∧ (Quad.head j).ticks=13 := by
    intro ⟨v,w⟩
    cases v <;> cases w <;> decide
  have width := (shape q).1
  have f : Has r (-19) 19 (Quad.head q).bits := by
    rw [Present,width] at u
    exact u
  have w := sound (f.append a.data) (first_ok q l)
  have d : Has (frame r 1) 0 (count l) (evolve (first q l) 13) := by
    intro i hi
    rw [w i hi,show elapsed (Stride.parse "13333")=13 by decide,frame]
    congr 1
    omega
  have b : LeftEq (frame r 1) (Line.clock 41 y) := by
    intro i hi
    have e := g i hi
    rw [Op.turn,width,(shape q).2] at e
    change run r 13 (i+13-19)=_ at e
    rw [show i+13-19=i-6 by omega] at e
    exact e
  have pre : Has (frame r 1) (-152) 152 (prior 8) := by
    have p := Recurrent.before (x:=ground) (fun _ _ => rfl) 8 (by decide)
    intro i hi
    rw [b _ (by omega),command_word 41 y _ (by omega) (by omega)]
    exact p i hi
  exact pre.append d

private theorem read {r y : Row} {q : Instruction} {l : Level}
    (a : At r (Quad.control q y) (phase l)) {t k : Nat} {p : List Bool} {b : Bool}
    (h : Hit q l t k p b) : run r (13+t) (-158+↑t+↑k)=b := by
  obtain ⟨u,w,v⟩ := h
  have f := sound (assembled a) w
  rw [u] at f
  rw [← v,f k (by omega)]
  unfold frame
  rw [translate,← run_add]
  congr 1
  omega

theorem tests {r y : Row} {n h : Nat} {l : Level} (a : Quad.Ready r y n h l) :
    run r 90 53=decide (X n l=0) ∧
    run r 92 (-6)=decide (n=0) ∧
    run r 96 53=decide (Y h l=0) := by
  let q := (decide (h=0),decide (n≠0))
  obtain ⟨qs,e⟩ : ∃ qs, letters n h=q::qs := by
    cases n with
    | zero => cases h <;> exact ⟨_,rfl⟩
    | succ n => exact ⟨_,rfl⟩
  have v : q.1=true ∨ low l=false := by simpa [q] using a.valid
  have f := a.legal
  rw [e,Quad.load] at f
  obtain ⟨i,j,k⟩ := checked q l v
  refine ⟨(read f i).trans ?_,(read f j).trans ?_,(read f k).trans ?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp [q,X]
    cases high l <;> simp
  · simp [q]
  · apply Bool.eq_iff_iff.mpr
    simp [q,Y]

end Rule30.Two.Feedback.Coupled
