import Rule30.TrackRideRelay

/-! Raw X and Y records on the moving register. Each full tape
uses distinct sites. All but the two or three command highs are
measured zeros in the register's ordinary background. -/
namespace Rule30.TrackRide
open RightMemory (Ready col)
open HiddenTile.Ivy.Fifo (Word)
open TrackGraft (code)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def X : List Int :=
  [12,-1,-3,-4,-6,-11,-13,-16,-18,5,-19,-21,-23,-25,-26,-27]

def Y : List Int :=
  [-2,-3,8,-7,-10,-11,-16,-17,-18,-20,-23,-24,
    -26,-30,9,-33,-34,-35,-38,-39,-42,-47,-48,6,-50,-52,-54,-55,-57,-62,-64,-67]

def Yfirst : List Int :=
  [-2,-3,39,-7,-10,-11,-16,-17,-18,-20,-23,-24,
   -69,-70,11,-74,-76,-77,-78,-82,-84,-86,-90,-91,
   -26,-30,9,-33,-34,-35,-38,-39,-42,-47,-48,6,-50,-52,-54,-55,-57,-62,-64,-67]

def pick (x : Row) (j : Int) (ps : List Int) := ps.map fun i => x (j+i)
def fired (b : Bool) (i : Int) := decide (0<i) && b
def enabled (b : Bool) (i : Int) := decide (0<i) && if i=11 then !b else b

def legal (p : List Int) (r : Nat) (live : List Int) := p.all fun i =>
  if i≤0 then !col (-i).toNat r else live.contains i

theorem distinct :
    X.Nodup ∧ Y.Nodup ∧ Yfirst.Nodup ∧ X.length=16 ∧ Y.length=32 ∧ Yfirst.length=44 ∧
    legal X 5 [12,5]=true ∧ legal Y 0 [9,6,8]=true ∧ legal Yfirst 0 [9,6,11,39]=true := by
  decide +kernel

variable {x : Row} {j : Int} {b : Bool}

theorem bank (h : Ready x j b) (ps ls : List Int) (t : Nat) (l : t<10) (f : Int → Bool)
    (a : legal ps t ls=true) (z : ∀i : Int,i≤0 → f i=false)
    (e : ∀i∈ls,run x t (j+i)=f i) : pick (run x t) j ps=ps.map f := by
  apply List.map_congr_left
  intro i p
  have q := List.all_eq_true.mp a i p
  by_cases u : i≤0
  · simp only [if_pos u,Bool.not_eq_true'] at q
    rw [z i u,show j+i=j-↑(-i).toNat by omega,Marker.columns h t l,q]
  simp [u] at q
  exact e i q

def firstY (x : Row) (j : Int) :=
  let w := pick x j Yfirst
  TrackBrake.trim (w.take 12) ++ TrackBrake.trim ((w.drop 12).take 12) ++
    TrackBrake.trim (w.drop 24)

theorem initial_Y (h : Ready x j b)
    (e : x (j+9)=b ∧ x (j+6)=b ∧ x (j+11)=(!b) ∧ x (j+39)=b) :
    firstY x j=if b then code true false++code true true else code true false := by
  have g := bank h Yfirst [9,6,11,39] 0 (by decide) (enabled b)
    distinct.2.2.2.2.2.2.2.2 (by intro i l;rw [enabled,decide_eq_false (by omega),Bool.false_and]) (by
      intro i l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rw [run]
      rcases l with rfl|rfl|rfl|rfl
      · exact e.1
      · exact e.2.1
      · exact e.2.2.1
      exact e.2.2.2)
  rw [run] at g
  rw [firstY,g]
  cases b <;> decide +kernel

theorem next_X (h : Ready x j b) (e : run x 5 (j+12)=b ∧ run x 5 (j+5)=b) :
    TrackBrake.trim (pick (run x 5) j X)=
      if b then code false false++code false true else [] := by
  rw [bank h X [12,5] 5 (by decide) (fired b) distinct.2.2.2.2.2.2.1
    (by intro i l;rw [fired,decide_eq_false (by omega),Bool.false_and]) (by
      intro i l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with rfl|rfl
      · exact e.1
      exact e.2)]
  cases b <;> decide +kernel

theorem fixed_Y (h : Ready x j true) :
    pick x j Y=code true false++code true true := by
  have e := sustained h
  have g := bank h Y [9,6,8] 0 (by decide) (fired true)
    distinct.2.2.2.2.2.2.2.1 (by intro i l;rw [fired,decide_eq_false (by omega),Bool.false_and]) (by
      intro i l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rw [run]
      rcases l with rfl|rfl|rfl
      · exact e.1
      · exact e.2.1
      exact e.2.2.1)
  rw [run] at g
  rw [g];decide +kernel

theorem live_pair (h : Ready x j true) (n : Nat) :
    let y := run x (10*n)
    let z := j+↑n
    pick y z Y=code true false++code true true ∧
    TrackBrake.trim (pick (run y 5) z X)=code false false++code false true ∧
    transfer y z := by
  have a := h.travel n
  have e := sustained a
  exact ⟨fixed_Y a,next_X a ⟨e.2.2.2.1,e.2.2.2.2.1⟩,e⟩

end Rule30.TrackRide
