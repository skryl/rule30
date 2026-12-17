import Rule30.TrackQuorumDFAResult

/-! One limiting Rule 30 orbit shadows arbitrarily large halting and
nonhalting Fixed inputs. A successful finite-state reader must wait
forever on this orbit, which consequently omits a finite word. -/
namespace Rule30.TrackQuorum.DFA
open TrackLyric.Half (rank large)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Pick individual cells on sufficiently long finite inputs. The resulting
row is used only for the obstruction, never as a legal finite input. -/
def limit (j : Int) := Half.board Two.CM.example3 0 (-j).toNat j

theorem room (k : Nat) : k≤Half.bound k := by
  have a : k<2^k := Nat.lt_two_pow_self
  unfold Half.bound
  omega

theorem agrees (p : Two.CM.Table) (x y k : Nat) (a : k≤rank p x y) (t : Nat) (i : Int)
    (h : t-i≤Half.bound k) : run (Half.board p x y) t i=run limit t i := by
  apply light_cone
  intro j b _
  have g := large Two.CM.example3 0 (-j).toNat
  by_cases d : k≤(-j).toNat
  · exact Half.same p Two.CM.example3 x y 0 (-j).toNat k a (by omega) 0 j (by omega)
  have := room (-j).toNat
  exact Half.same p Two.CM.example3 x y 0 (-j).toNat (-j).toNat
    (by omega) (by omega) 0 j (by omega)

def view (site : Nat → Int) (time : Nat → Nat) (r : Row) (i : Nat) :=
  run r (time i) (site i)

def Correct (M : Reader α) (q : α) (site : Nat → Int) (time : Nat → Nat) :=
  ∀p x y,Accept M q (view site time (Half.board p x y)) ↔ Two.CM.Terminates p ⟨0,x,y⟩

variable {α : Type} {M : Reader α} {pool : List α} {q : α} {n : Nat}
variable {site : Nat → Int} {time : Nat → Nat}

theorem bounded (f : Nat → Int) (T : Nat) : ∃k : Nat,∀i<T,f i≤k := by
  induction T with
  | zero => exact ⟨0,fun i h => by omega⟩
  | succ T ih =>
    obtain ⟨k,b⟩ := ih
    refine ⟨k+(f T).toNat,fun i h => ?_⟩
    by_cases l : i=T
    · subst i;omega
    have := b i (by omega)
    omega

theorem matchesLimit (site : Nat → Int) (time : Nat → Nat) (T : Nat) :
    ∃k,∀x,Agree T (view site time (Half.board Two.CM.example3 x k)) (view site time limit) := by
  obtain ⟨k,b⟩ := bounded (fun i => (time i:Int)-site i) T
  refine ⟨k,fun x i l => ?_⟩
  have a := large Two.CM.example3 x k
  have h : (time i:Int)-site i≤k := b i l
  have := room k
  exact agrees Two.CM.example3 x k k (by omega) _ _ (by omega)

/-- The limiting stream stays in the waiting region at every date. -/
theorem forever (a : Correct M q site time) (T : Nat) :
    Live M (state M q (view site time limit) T) := by
  obtain ⟨k,b⟩ := matchesLimit site time T
  have c : Agree T (view site time (Half.board Two.CM.example3 1 k))
      (view site time (Half.board Two.CM.example3 0 k)) :=
    fun i l => (b 1 i l).trans (b 0 i l).symm
  rw [←(b 1).state_eq M q T (by omega)]
  apply waitingUntil c _ _ T (by omega)
  · rw [a,Two.CM.example3_result];omega
  rw [a,Two.CM.example3_result];omega

/-- A single word is absent from the limiting observation on *every*
fixed schedule for which this receiver can be correct at any start state. -/
theorem gap (cap : Covers M pool) (bound : pool.length≤n) :
    ∃w : List Bool,w.length≤budget n n ∧
      ∀q site time,Correct M q site time → ∀T,¬Seen T (view site time limit) w := by
  obtain ⟨w,l,e⟩ := danger cap bound
  refine ⟨w,l,fun q site time a T h => ?_⟩
  obtain ⟨t,b,d⟩ := h
  exact e _ (block (fun i _ => forever a i) t b d)

theorem stationaryGap (cap : Covers M pool) (bound : pool.length≤n)
    (a : Correct M q (fun _ => 0) id) :
    ∃w : List Bool,11≤w.length ∧ w.length≤budget n n ∧ ∀T,¬Seen T (column limit) w := by
  obtain ⟨w,l,e⟩ := gap cap bound
  have b : Shared limit := by
    intro t h
    have y : t-((0:Int))≤Half.bound t := by have := room t;omega
    have g := large Two.CM.example3 0 t
    rw [column,←agrees Two.CM.example3 0 t t (by omega) t 0 y]
    exact ordinary _ t h
  have d : ∀T,¬Seen T (column limit) w := e _ _ _ a
  exact ⟨w,Nat.le_of_not_gt (fun c => d 11385 (rich b w (by omega))),l,d⟩

end Rule30.TrackQuorum.DFA
