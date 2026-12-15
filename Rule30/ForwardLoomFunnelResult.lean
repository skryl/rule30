import Rule30.ForwardLoomFunnelEncoding
import Rule30.ForwardLoomFunnelRoute

/-! The initial tape has no 11. Its first 11 comes from the
phase-two command processing a generated one. This is marked
writing on a growing source. The negative source drains. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Seven.Edge.Sound (Break alarmBit Failed)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three two verdict missing first)

variable (xs : Word) (v : Bool)

theorem intrinsic :
    let x := code.row (v::xs)
    let s := task xs v
    let c := reader xs v
    x=c.x ∧ c.Loaded program ∧
    (Halts CTS.next target.marked s ↔ Halts CTS.next written s) ∧
    (Halts CTS.next written s ↔ issues c) ∧
    (alarmBit.eventually x ↔ issues c) ∧
    (Failed x ↔ issues c) ∧
    ((∃i,three x i) ↔ issues c) ∧
    ((∃i,two x i) ↔ issues c) := by
  have a : alarmBit.eventually (board xs v) ↔ v=true := by
    cases v
    · exact iff_of_false (dark xs).safe.1 (by decide)
    exact iff_of_true ⟨_,(signal xs).first.1⟩ rfl
  have g : Failed (board xs v) ↔ v=true := by
    cases v
    · exact iff_of_false (dark xs).safe.2 (by decide)
    exact iff_of_true (signal xs).failed rfl
  dsimp only
  rw [encoded,marks,writes,issued]
  have e := Watched.Control.Seven.Edge.Sound.Port.Vertical.verdict (base xs v)
  exact ⟨rfl,loaded xs v,Iff.rfl,Iff.rfl,a,g,e.1.trans a,e.2.trans a⟩

theorem physical :
    let t := contact xs
    let f := failure xs
    let x := code.row (true::xs)
    let c := reader xs true
    let i := size xs.length+1
    route c i (stamp xs true i) ∧
    t=c.P*stamp xs true i ∧
    (∀k w,c.parse (Ruler.frame x t) k w=true ↔ k=3*i ∧ w=packet) ∧
    c.tap (3*i+4)+↑t=place xs.length ∧
    run x t (place xs.length)=true ∧
    Break x f ∧ first (three x) f ∧ first (two x) f ∧
    ¬reads xs (change xs) ∧ stable xs (change xs) := by
  have q := missing (signal xs) (by
    rw [endDate]
    unfold Watched.Control.Seven.Edge.Sound.Port.test
    omega)
  dsimp only
  rw [encoded]
  exact ⟨(routeTime xs true _ _).mpr ⟨active xs,rfl⟩,(time xs).symm,output xs,position xs true,
    literal xs true,signal xs,q.1,q.2,flipped xs⟩

end Rule30.ForwardLoom.Funnel
