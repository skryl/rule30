import Rule30.CompassBellCrestTempoFieldBell

/-! The observable here is the stationary alarm on all ticks.
These edits are diagnostics on independent copies of physical rows. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
open Restart (Bits)
open Port (port contact)
open Five.Stock (flip)

def influence (x : Row) (i : Int) :=
  detector.eventually x ↔ ¬detector.eventually (flip x i)

variable {x z : Row} {n k : Nat} {p : Int}

theorem near (n : Nat) : origin n 1=port n := by unfold origin;omega

theorem Shell.output (h : Shell x n 1) (m : 89≤n) :
    detector.eventually x ↔ run x 8 (port n)=true :=
  outcome (alarm h.next h.low (by omega))

theorem Shell.reaches (h : Shell x n 1) (m : 89≤n) (i : Int) (hi : 0≤i) :
    uses x (port n) i ↔ influence x (port n+i) := by
  have e := h.flip (i:=port n+i) (by rw [near];omega)
  rw [uses,influence,h.output m,e.output m]
  cases run x 8 (port n) <;> cases run (Five.Stock.flip x (port n+i)) 8 (port n) <;> decide

theorem isValid (w : Bits) (k : Nat) (l : 0<k) :
    Valid (run (Field.code.row w) (8*k)) (-↑k) := by
  have g := prepared w (k-1)
  rwa [stage,Field.site,show -↑(k-1)-1= -↑k by omega,Nat.sub_add_cancel l] at g

theorem change (h : Trace x n 2 z p) (m : 89≤n) (v : Valid z p) :
    let j := port n
    let y := run x 8
    let y' := step (flip (run x 7) j)
    y'=flip y (j+1) ∧
      ∃ i : Int, 2≤i ∧ i≤4 ∧ (influence y (j+i) ↔ ¬influence y' (j+i)) := by
  dsimp only
  have f := h.pair.atPulse v
  have g := h.next.pair.dispatch v.1.1.restored
  rw [near,different] at g
  have h0 := h.1.next
  have h1 := h0.flip (i:=port n+1) (by rw [near];omega)
  rw [h0.reaches m _ (by decide),h0.reaches m _ (by decide),h0.reaches m _ (by decide),
    h1.reaches m _ (by decide),h1.reaches m _ (by decide),h1.reaches m _ (by decide)] at g
  have u := isolated f.1 f.2.1
  rw [show origin n 2-1=port n by unfold origin;omega,
    show origin n 2=port n+1 by unfold origin;omega] at u
  change step (flip (run x 7) (port n))=flip (run x 8) (port n+1) at u
  rw [u]
  refine ⟨rfl,?_⟩
  rcases g with a|a|a
  · exact ⟨2,by decide,by decide,a⟩
  · exact ⟨3,by decide,by decide,a⟩
  exact ⟨4,by decide,by decide,a⟩

theorem selection (k : Nat) (w : Bits) (l : 3≤k) :
    let x := run ((code k).row w) (8*(k-2))
    let j := port (margin k)
    let y := run x 8
    let y' := step (flip (run x 7) j)
    y'=flip y (j+1) ∧
      ∃ i : Int, 2≤i ∧ i≤4 ∧ (influence y (j+i) ↔ ¬influence y' (j+i)) := by
  have h := follows k (k-2) w (by omega)
  rw [show k-(k-2)=2 by omega] at h
  exact change h (by unfold margin;omega) (isValid w _ (by omega))

theorem polarity (k : Nat) (w : Bits) (l : 2≤k) :
    let x := run ((code k).row w) (8*(k-1)+7)
    let n := margin k
    x (port n-1)=(!report k w) ∧
      Outcome (flip x (port n-1)) 0 (!report k w) (contact n 1+20) := by
  have h := follows k (k-1) w (by omega)
  rw [show k-(k-1)=1 by omega] at h
  have a := h.pair.atPulse (isValid w _ (by omega))
  rw [near] at a
  have g := h.next.2.2 1 (by decide)
  rw [endPoint,Int.sub_add_cancel,
    show -↑(k-1)-1+1= -↑k+1 by omega,←run_add (Field.code.row w),
    show 8*(k-1)+8=8*k by omega] at g
  have b := isolated a.1 a.2.1
  dsimp only
  rw [run_add,report,←g]
  refine ⟨a.2.2,?_⟩
  let n := margin k
  let y := run ((code k).row w) (8*(k-1))
  have e : run (flip (run y 7) (port n-1)) 1=flip (run y 8) (port n) := b
  have q : Shell (run (flip (run y 7) (port n-1)) 1) n 0 := by
    rw [e]
    exact h.1.next.flip (by rw [endPoint];unfold n;omega)
  have u := alarm q (by
    rw [e,Five.Stock.flip,if_neg (by rw [endPoint];omega)]
    exact h.1.low) (by unfold n margin;omega)
  rwa [e,Five.Stock.flip,if_pos rfl] at u

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
