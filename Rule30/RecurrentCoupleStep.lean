import Rule30.RecurrentCoupleLive

/-!
The output of a nonlinear read commands a new pair indefinitely.
The initial pair consists of two independently set physical bits,
with the remaining row fixed.
-/
namespace Rule30.Recurrent.Couple

theorem duration (w : Bool) : stage w ≤ 7 := by cases w <;> decide

variable {y : Row} {w : Bool} {d : Nat}

theorem travel (y : Row) (w : Bool) (ok : Good d) :
    advanceContact y w false d =
      fun i => Ruler.frame y (13*d+stage (!w)-stage w) (i-19*(d:Int)) := by
  have := duration w
  have := ok.1
  funext i
  change Ruler.frame (Ruler.frame y (24-stage w)) (13*d-24+stage (!w)) _ = _
  rw [← Ruler.add,show 24-stage w+(13*d-24+stage (!w))=13*d+stage (!w)-stage w by omega]

theorem arrival (z : Row) (w : Bool) (ok : Good d) :
    (fun i => Ruler.frame (fun j => z (j+24)) (13*d-24+stage (!w)) (i-19*(d:Int))) =
      view (advanceRow z d) quiet quiet (!w) := by
  have := ok.1
  rw [ordinary_view]
  funext j
  change Ruler.frame (fun i => z (i-(-24))) _ _ = _
  unfold Ruler.frame advanceRow
  rw [translate,translate,← run_add]
  congr 1 <;> omega

theorem Live.next (a : Live y w) (r : Bool) (ok : Good d) :
    Live (advanceContact y w r d) (!w) ∧
    stored (advanceContact y w r d) (!w) = source (sentRow y w r 38) := by
  obtain ⟨x,g,e,h,u,_,v⟩ := view_as a
  have returned := relay u e h r ok
  unfold advanceContact
  rw [v,arrival _ _ ok]
  exact ⟨⟨_,_,_,_,returned,rfl⟩,ordinary_stored returned _⟩

theorem Live.step (a : Live y w) (e : Pair) (r : Bool) (ok : Good d) :
    let z := advanceContact (mark y (slot w) e) w r d
    Live z (!w) ∧ stored z (!w) = source (law (both (stored y w) e) ^^ r) := by
  have b := a.marked e
  have t := b.next r ok
  rw [b.read,stored,stored,sample] at t
  exact t

def raw := Recurrent.seed 102 (word (label false))
def input (p : Pair) := view raw (p.1,!p.2) quiet false

theorem raw_ready : Ready raw (label false) := loaded _

theorem begin (p : Pair) : Live (input p) false := ⟨_,_,_,_,raw_ready,rfl⟩

theorem independent (p : Pair) : stored (input p) false = p := by
  rw [input,positions,written raw_ready]
  simp [both,source]

theorem except (p : Pair) (i : Int) (u : i ≠ 69) (v : i ≠ 70) :
    input p i = Ruler.frame raw 3 i := by
  change mark (run raw 3) 72 (p.1,!p.2) (i+3) = run raw 3 (i+3)
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp [mark,Dual.mark,toggle,show i+3 ≠ 72 by omega,
    show i+3 ≠ 73 by omega]

def tail := Ruler.frame ground 3

theorem negative (p : Pair) (i : Int) (h : i < -278) : input p i = tail i := by
  rw [except _ _ (by omega) (by omega)]
  unfold tail Ruler.frame
  apply light_cone
  intro j _ hi
  exact seed_left _ _ _ (by omega)

theorem periodic (i : Int) (h : i < -278) : tail (i-12238) = tail i := by
  unfold tail Ruler.frame
  rw [show i-12238+↑(3:Nat)=i+↑(3:Nat)-12238 by omega,← translate]
  apply light_cone
  intro j _ hi
  exact Recurrent.periodic j (by omega)

theorem positive (p : Pair) (i : Int) (h : 102 ≤ i) : input p i = false := by
  rw [except _ _ (by omega) (by omega)]
  have z := Cascade.ahead raw 101 (fun j hj => seed_right _ _ _ (by omega)) 3
    (101-i) (by omega)
  unfold Cascade.frame at z
  rwa [Ruler.frame,show i+↑(3:Nat)=101+↑(3:Nat)-(101-i) by omega]

theorem blank (p : Pair) : Line.Blank (input p) := fun i hi => positive _ _ (by omega)

end Rule30.Recurrent.Couple
