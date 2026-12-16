import Rule30.ForwardLoomTreadleSignal

/-! The three first-layer inputs and the second-layer output
occupy single sites throughout an arbitrarily long stream. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly (Phase data width cost)
open HiddenTile.Holly.Home.Nine

variable {x : Row} {q : Four} {m : Nat} {w : Stream}

theorem Ready.read (g : Ready x q w m) (k j : Nat) (l : j<8) :
    run x (12287*k) ↑j=(data (label q w m k)).testBit j := by
  have h := Aligned.after g k
  have a : 8≤width (state (feed m w) 0 (station q) k) :=
    (show ∀i : Phase,8≤width i by decide) _
  have u := h.word j (by omega)
  rw [Int.zero_add] at u
  exact u.symm

theorem Ready.entrance (g : Ready x q w m) (n : Nat) :
    run x (356323*n) 7=(history q w n).old ∧
    (!run x (356323*n) 4)=(history q w n).young ∧
    (!run x (356323*n) 6)=(history q w n).d := by
  have h (j : Nat) (l : j<8) := g.read (29*n) j l
  simp only [arrive,show 12287*(29*n)=356323*n by omega] at h
  obtain ⟨u,v,d⟩ := entry (history q w n)
  exact ⟨(h 7 (by decide)).trans u,(congrArg Bool.not (h 4 (by decide))).trans v,
    (congrArg Bool.not (h 6 (by decide))).trans d⟩

theorem Ready.write (g : Ready x q w m) (n : Nat) :
    run x (356323*n+147444) 7=(history q w n).fresh (w n) ∧
    (!run x (356323*n+184305) 4)=hit q w n ∧
    (!run x (356323*n+184305) 6)=(history q w n).fresh (w n) := by
  have h := g.read (29*n+12) 7 (by decide)
  have a (j : Nat) (l : j<8) := g.read (29*n+15) j l
  rw [inside _ _ _ _ _ (by decide),script,cut12,
    show 12287*(29*n+12)=356323*n+147444 by omega] at h
  simp only [inside _ _ _ _ 15 (by decide),script,cut15,dist,
    show 12287*(29*n+15)=356323*n+184305 by omega] at a
  obtain ⟨u,v,d⟩ := update (history q w n) (w n)
  exact ⟨h.trans u,(congrArg Bool.not (a 4 (by decide))).trans v,
    (congrArg Bool.not (a 6 (by decide))).trans d⟩

theorem costAt (w : Stream) (m n p : Nat) (a : m≤n) (l : p<4) :
    cost (feed m w (29*n+(15+p))).pre=5 := by
  rw [lookup _ _ _ _ (by omega),script,enable,decide_eq_true a]
  exact (show ∀e : Bool,∀j : Fin 4,cost (opcode (block true e)[15+j.val]!).pre=5
    by decide +kernel) (w n) ⟨p,l⟩

theorem Ready.level (g : Ready x q w m) (n p : Nat) (a : m≤n) (l : p<4) :
    run x (356323*n+185743+12287*p) sensor=false ↔
      hit q w n=true ∧ p=index q w n := by
  rw [show 356323*n+185743+12287*p=anchor (29*n+(15+p))+486
    by unfold anchor period;omega,Aligned.hears g _ _ (by decide),heard,costAt w m n p a l]
  have e := enabled q w m n (15+p) (by omega)
  unfold label at e
  have z : rhythm 5 486=true := by decide
  rw [z]
  simp [a,e]

end Rule30.ForwardLoom.Treadle
