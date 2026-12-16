import Rule30.ForwardLoomSelvedgeTrim
import Rule30.ForwardLoomTreadleLine

/-! Any finite interval of the second Rule 110 update can be
read with a common initial register and common periodic tails.
No later part of the row affects the installation or the alarms. -/
namespace Rule30.ForwardLoom.Selvedge
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open Treadle (raw empty station index event)
open Braid.Scan (step110)

def sweep (v : Row) (j : Int) := Treadle.feed 4 (raw v j)
def steps (m : Nat) := 29*(m+4)
def source := station empty
def line (v : Row) (j : Int) (m : Nat) := board (sweep v j) source (steps m)
def reports (v : Row) (j : Int) (m t : Nat) :=
  ∃k,k<m ∧ step110 (step110 v) (j+↑k)=true ∧
    t=anchor (event empty (raw v j) (k+4))

theorem interval (v w : Row) (j : Int) (m : Nat)
    (h : ∀i : Int,j-2≤i → i<j+↑m+2 → v i=w i) : line v j m=line w j m := by
  apply finite
  intro k u
  unfold steps at u
  have e : raw v j (k/29)=raw w j (k/29) := by
    unfold raw
    exact h _ (by omega) (by omega)
  rw [sweep,sweep,Treadle.feed,Treadle.feed,Treadle.script,Treadle.script,e]

theorem reportsAt (v : Row) (j : Int) (m t : Nat) :
    dates (sweep v j) source (steps m) t ↔ reports v j m t := by
  unfold dates sweep source
  have id (u : Nat) : state (Treadle.feed 4 (raw v j)) 0 (station empty) u=
      Treadle.label empty (raw v j) 4 u := rfl
  simp only [id]
  constructor
  · rintro ⟨u,l,q,r⟩
    rw [Treadle.activeAt] at r
    obtain ⟨n,e,b,p⟩ := r
    rw [p] at l q
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Nat.add_comm 4 k] at b q l
    refine ⟨k,?_,by rwa [←Treadle.second],q⟩
    unfold steps event at l
    omega
  rintro ⟨k,l,b,rfl⟩
  have e := Treadle.position empty (raw v j) (k+4)
  refine ⟨event empty (raw v j) (k+4),?_,rfl,(Treadle.activeAt empty (raw v j) 4 _).mpr
    ⟨k+4,by omega,by rwa [Treadle.second],rfl⟩⟩
  unfold steps event
  omega

theorem alarm (v : Row) (j : Int) (m t : Nat) :
    (found (line v j m) t ↔ reports v j m t) ∧
    (detector.fires (run (line v j m) t) ↔ reports v j m t) := by
  rw [←reportsAt]
  exact (initial (sweep v j) source (steps m)).alarm _

theorem read (v : Row) (j : Int) (m u r : Nat) (l : u≤steps m) (p : r<8) :
    run (line v j m) (period*u) ↑r=run (Treadle.board empty (raw v j) 4) (period*u) ↑r := by
  have h := initial (sweep v j) source (steps m)
  have g := h.atTick u (Nat.le_trans l (fits _))
  rw [kept _ _ _ _ l] at g
  have width : 8≤HiddenTile.Holly.width (state (sweep v j) 0 source u) :=
    (show ∀s : Phase,8≤HiddenTile.Holly.width s by decide) _
  rw [period,Treadle.Ready.read (Treadle.starts _ _ _) _ _ p]
  simpa only [Int.zero_add] using (g.word r (by omega)).symm

theorem row (v : Row) (j : Int) (m k : Nat) (l : k<m) :
    let x := line v j m
    let t := 356323*(k+4)
    run x t 7=step110 v (j+↑k-1) ∧
    (!run x t 4)=step110 v (j+↑k) ∧
    run x (t+147444) 7=step110 v (j+↑k+1) ∧
    (!run x (t+184305) 4)=step110 (step110 v) (j+↑k) := by
  dsimp only
  have a (r s : Nat) (h : s≤15) (p : r<8) :=
    read v j m (29*(k+4)+s) r (by unfold steps;omega) p
  have w (s : Nat) : period*(29*(k+4)+s)=356323*(k+4)+12287*s := by unfold period;omega
  simp only [w] at a
  obtain ⟨h,b,c,d⟩ := Treadle.Line.row (show Treadle.Line (Treadle.board empty (raw v j) 4) v j from
    Treadle.starts _ _ _) k
  exact ⟨(a 7 0 (by decide) (by decide)).trans h,
    (congrArg Bool.not (a 4 0 (by decide) (by decide))).trans b,
    (a 7 12 (by decide) (by decide)).trans c,
    (congrArg Bool.not (a 4 15 (by decide) (by decide))).trans d⟩

end Rule30.ForwardLoom.Selvedge
