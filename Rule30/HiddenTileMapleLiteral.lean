import Rule30.HiddenTileMapleHigh

/-! With a live suffix either occupied veto changes eventual
detection. A generated mark or miss can also decide which one
of the two literal entries of the next card is decisive. -/
namespace Rule30.HiddenTile.Maple
open Difference.Pivot.Port (Card applyAll Live dual extend)
open Rotor.Front.Pair.Compass.Queue.Flare.Column (detects)
open Birch (At)
open Spruce (reader)

variable {x y : Row} {j : Int} {s : Bool} {as cs : List Card} {c : Card}

theorem State.active (g : State x j s (as++c::cs) y)
    (p : Cedar.occupied (tape x j as.length)) :
    At reader (tape x j as.length) 0 0 [] 0 29 ∧
    At reader (tape x j as.length) 49 3 [] 98 122 ∧
    Reset x j as cs y 0 738 ∧ Reset x j as cs y 98 831 := by
  have q := g.window
  have e := (Cedar.transcript q 0).2.2.2.2.2.mp p
  rw [e] at q
  exact ⟨q.writerSite,q.childSite,g.writer e,g.child e⟩

theorem decisive (s : Bool) (as : List Card) (c : Card) (l : Live cs)
    (p : Cedar.occupied (tape (load s (as++c::cs)) (start (as++c::cs).length) as.length)) :
    let x := load s (as++c::cs)
    let j := start (as++c::cs).length
    (missed (editedRun x j as.length 0 738) ↔ ¬missed (run x)) ∧
    (missed (editedRun x j as.length 98 831) ↔ ¬missed (run x)) := by
  have g := initial s (as++c::cs)
  have e := (Cedar.transcript g.window 0).2.2.2.2.2.mp p
  have h : applyAll false cs=(!applyAll true cs) := dual l true
  dsimp only
  rw [(g.vetoWriter e).event,(g.vetoChild e).event,g.trace.event,extend,applyAll,e,h]
  cases applyAll true cs <;> simp

theorem decision (s : Bool) (as : List Card) (c : Card) (h : Live cs) (l r : Bool) :
    (¬(detects (load s (as++c.flip l r::cs)) ↔ detects (load s (as++c::cs)))) ↔
      (if applyAll s as then r else l)=true := by
  rw [(initial _ _).pair,(initial _ _).pair,extend,extend,applyAll,applyAll]
  have u := dual h (c.use (applyAll s as))
  have m : (c.flip l r).use (applyAll s as)=
      if (if applyAll s as then r else l) then !c.use (applyAll s as)
      else c.use (applyAll s as) := by
    obtain ⟨x,y⟩ := c
    cases x <;> cases y <;> cases l <;> cases r <;> cases applyAll s as <;> rfl
  rw [m]
  by_cases p : (if applyAll s as then r else l)=true
  · rw [if_pos p,u]
    cases applyAll (c.use (applyAll s as)) cs <;> simp [p]
  rw [if_neg p];simp [p]

theorem choice (s : Bool) (as : List Card) (c d : Card) (h : Live cs) :
    let x := load s (as++c::d::cs)
    let y := tape x (start (as++c::d::cs).length) as.length
    (¬(detects (load s (as++c::d.flip false true::cs)) ↔ detects x) ↔ Cedar.occupied y) ∧
    (¬(detects (load s (as++c::d.flip true false::cs)) ↔ detects x) ↔ ¬Cedar.occupied y) := by
  have a := decision s (as++[c]) d h false true
  have b := decision s (as++[c]) d h true false
  simp only [List.append_assoc,List.singleton_append,extend,applyAll] at a b
  have g := initial s (as++c::d::cs)
  dsimp only
  rw [a,b,(Cedar.transcript g.window 0).2.2.2.2.2]
  cases c.use (applyAll s as) <;> simp

/-- Once set, the flag survives every subsequent card. -/
def Sticky (cs : List Card) := ∀ c∈cs,c.second=true

theorem sustained (h : Sticky cs) : applyAll true cs=true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [applyAll,show c.use true=true from h c (by simp)]
    exact ih (fun d l => h d (by simp [l]))

def Found (x : Row) (j : Int) (cs : List Card) :=
  ∃ as c ds,cs=as++c::ds ∧ Cedar.occupied (tape x j as.length)

theorem State.found (g : State x j false cs y) (h : Sticky cs) :
    Found x j cs ↔ applyAll false cs=true := by
  constructor
  · rintro ⟨as,c,ds,rfl,p⟩
    rw [extend,applyAll,(Cedar.transcript g.window 0).2.2.2.2.2.mp p]
    exact sustained (fun e l => h e (by simp [l]))
  intro e
  obtain ⟨as,c,rfl⟩ := List.eq_nil_or_concat cs |>.resolve_left (by
    intro z
    rw [z,applyAll] at e
    contradiction)
  rw [List.concat_eq_append] at g e ⊢
  rw [extend,applyAll,applyAll] at e
  exact ⟨as,c,[],rfl,(Cedar.transcript g.window 0).2.2.2.2.2.mpr e⟩

theorem marked (h : Sticky cs) :
    detects (load false cs) ↔ Found (load false cs) (start cs.length) cs :=
  (initial _ _).pair.trans ((initial _ _).found h).symm

end Rule30.HiddenTile.Maple
