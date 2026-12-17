import Rule30.TrackForkWindow

/-! The live one-hot trigger in an extended, retained slot creates two
separately effective data bits. Change either of them, or both, in
the generated row. Exactly the corresponding X outputs change. -/
namespace Rule30.TrackFork
open TrackBrake
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 400000

def edit (x : Row) (z : Int) (c f : Bool) : Row :=
  let u := if c then x else flip x (z+3)
  if f then u else flip u (z+11)

def pairBits (u : Nat) (c f : Bool) :=
  let v := if c then u else toggle u 3
  if f then v else toggle v 11

theorem Window.edit {x : Row} {z : Int} {k u : Nat} (h : Window x z k u) (c f : Bool) :
    Window (TrackFork.edit x z c f) z k (pairBits u c f) := by
  cases c <;> cases f
  · exact (h.change 3).change 11
  · exact h.change 3
  · exact h.change 11
  exact h

theorem truth (c f : Bool) :
    let u := pairBits (hop (stack true true true)) c f
    peek u=(c,false,true,f,false) ∧ peek (hop u)=(c,c,false,false,f) := by
  decide +revert +kernel

theorem trigger (q : Bool) :
    peek (hop (toggle (stack true true q) 3))=(false,false,false,false,false) := by
  decide +revert +kernel

theorem intervene {x : Row} {z : Int} (m : Window x z 0 (stack true true true))
    (c f : Bool) :
    let u := edit (run x 20) (z-20) c f
    pins u (z-20)=(c,false,true,f,false) ∧
      pins (run u 20) (z-40)=(c,c,false,false,f) := by
  have w := m.next.edit c f
  rw [show z-40=z-20-20 by omega]
  exact ⟨(w.observe (by decide)).trans (truth c f).1,
    (w.next.observe (by decide)).trans (truth c f).2⟩

theorem grows {x : Row} {z : Int} {q : Bool} (m : Window x z 0 (stack true true q)) :
    pins x z=(true,true,false,false,false) ∧
    pins (run x 20) (z-20)=(true,false,true,true,false) ∧
    pins (run (flip x (z+3)) 20) (z-20)=(false,false,false,false,false) := by
  have a := m.observe (by decide)
  have b := m.next.observe (by decide)
  have c := ((m.change 3).next.observe (by decide)).trans (trigger q)
  have z : ∀r : Bool,peek (stack true true r)=(true,true,false,false,false) := by decide +kernel
  exact ⟨a.trans (z _),b.trans (tables true true q).1,c⟩

variable {w : Word} {d i : Nat}

theorem routed (v : w[2^(d+1)*i]?=some true) :
    let x := board true d w
    let z := point d (2^(d+1)*i) 3-stop d
    Window (run x (stop d)) z 0 (stack true true (decide (i%2=1))) := by
  have m := (slot (p:=true) (d:=d) v (r:=3) (by decide)).window (selected _ _).1
  rw [(selected _ _).2] at m
  exact m

/-- A single ordinary path is the case c=f=true. The other three
rows start at the generated state, differing only at +3 and/or +11. -/
theorem reuse (v : w[2^(d+1)*i]?=some true) (h : i%2=1) :
    let x := board true d w
    let z := point d (2^(d+1)*i) 3
    let t := stop d
    observe x z t=(true,true,false,false,false) ∧
    observe x z (t+20)=(true,false,true,true,false) ∧
    observe x z (t+40)=(true,true,false,false,true) ∧
    pins (run (flip (run x t) (z+3-t)) 20) (z-↑(t+20:Nat))=(false,false,false,false,false) ∧
    ∀c f,
      let u := edit (run x (t+20)) (z-↑(t+20:Nat)) c f
      pins u (z-↑(t+20:Nat))=(c,false,true,f,false) ∧
      pins (run u 20) (z-↑(t+40:Nat))=(c,c,false,false,f) := by
  have m := routed v
  simp only [decide_eq_true h] at m
  obtain ⟨a,b,c⟩ := grows m
  dsimp only
  let x := board true d w
  let z := point d (2^(d+1)*i) 3
  let t := stop d
  have z₂ : z-(↑(t+20:Nat))=z-t-20 := by omega
  have z₄ : z-(↑(t+40:Nat))=z-t-40 := by omega
  unfold observe
  rw [z₂,z₄,show z+3-t=z-t+3 by omega,run_add x t 20,run_add x t 40]
  refine ⟨a,b,?_,c,fun r s => intervene m r s⟩
  have e := (intervene m true true).2
  change pins (run (run (run x t) 20) 20) _=_ at e
  rw [←run_add (run x t) 20 20] at e
  exact e

end Rule30.TrackFork
