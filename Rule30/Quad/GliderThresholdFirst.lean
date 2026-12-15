import Rule30.Quad.GliderThresholdApproach

/-! A moving head aligned with the stationary detector after six
idle operations gives the first occurrence of the word. -/
namespace Rule30.Quad.Glider.Threshold
open Ruler Packet
open Branch (Block)
open Tally (program Machine deck elapsed count)

def pause : Tally.Op := .test true false

def First (x : Row) (t : Nat) := signal x t ∧ ∀ u<t,¬signal x u

theorem single {x : Row} {t s : Nat} (h : First x t) (g : First x s) : t=s := by
  rcases Nat.lt_trichotomy t s with a|a|a
  · exact False.elim (g.2 _ a h.1)
  · exact a
  exact False.elim (h.2 _ a g.1)

theorem straight {p : Tally.Program} {i : Nat} (d : Nat)
    (pad : ∀ k,i≤k → k<i+d → p k=pause) :
    elapsed p (i+d)=elapsed p i+3864*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,elapsed,ih (fun k a b => pad k a (by omega)),pad _ (by omega) (by omega)]
    rw [show pause.ticks=3864 by decide]
    omega

theorem aligned (w : Block) (i : Nat) (lo : 6≤i) (hi : i≤w.length)
    (a : source w.length-5048*↑i+↑(elapsed (program w) i)= -78)
    (pad : ∀ k,i-6≤k → k<i → program w k=pause) :
    First (seed w) (elapsed (program w) i) := by
  let p := program w
  let t := elapsed p (i-6)
  have e : elapsed p i=t+1932*12 := by
    have z := straight (p:=p) (i:=i-6) 6 (by intro k u v;exact pad k u (by omega))
    rw [Nat.sub_add_cancel lo] at z
    exact z
  have h : ∀ k<12,deck (Tally.tail p (i-6)) k=idle := by
    intro k hk
    rw [deck,Tally.tail]
    change (if _ then (program w _).first else (program w _).second)=_
    rw [pad _ (by omega) (by omega)]
    split <;> rfl
  have u := through ((machine w).run (i-6)).ready h (by
    change elapsed (program w) i=t+1932*12 at e
    unfold t p at e
    omega)
  refine ⟨crosses hi a,?_⟩
  intro s g
  by_cases far : s+15640≤elapsed (program w) i
  · exact quietThrough hi a far
  intro f
  change elapsed (program w) i=t+1932*12 at e
  apply u.2 s (by change t≤s;omega) (by change s<t+1932*12;omega)
  intro k
  have r := high w (s+k.val) (-54-↑(s+k.val:Nat))
    (by unfold edge time source at *;omega)
  rw [frame,frame,Int.sub_add_cancel] at r
  rw [←r]
  exact f k

end Rule30.Quad.Glider.Threshold
