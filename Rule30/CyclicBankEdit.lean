import Rule30.CyclicBankClock

/-! Exact writeback. Before writing and again at the appropriate
generated phase, any subset of a fixed payload class differs in
exactly one physical site per edited presence bit. All remaining
sites coincide, including the entire unread bank. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def pin (i : Int) := 241-272*i
def phase (b : Bool) : Nat := if b then 1 else 16
def Stable (u v : Bank) (p : Nat) :=
  ∀ i, (u i).high=(v i).high ∧ ((u i).present≠(v i).present → p=0 ∨ p=phase (u i).high)

private theorem rawSame (x y b : Bool) (k : Fin 272) :
    (view 0 k.val ⟨x,b⟩=view 0 k.val ⟨y,b⟩) ↔ x=y ∨ k.val≠241 := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem lateSame (x y b : Bool) (k : Fin 272) :
    (view (phase b) k.val ⟨x,b⟩=view (phase b) k.val ⟨y,b⟩) ↔ x=y ∨ k.val≠241 := by
  decide +revert +kernel

theorem generated (s : Bank) (i : Int) (n : Nat) :
    let t := 17*n+phase (s i).high
    run (row s) (17*n) (pin i+↑(17*n))=(!(s i).present) ∧
    run (row s) t (pin i+↑t)=(s i).present := by
  have l : phase (s i).high≤16 := by unfold phase;split <;> decide
  have a : ∀ x b, view 0 241 ⟨x,b⟩=(!x) ∧ view (phase b) 241 ⟨x,b⟩=x := by decide +kernel
  have e := read s n i 0 241 (by decide)
  have f := read s n i (phase (s i).high) 241 (by omega)
  dsimp only
  rw [pin,show 241-272*i+↑(17*n:Nat)= -272*i+↑(17*n+0)+↑(241:Nat) by omega,
    show 241-272*i+↑(17*n+phase (s i).high)= -272*i+↑(17*n+phase (s i).high)+↑(241:Nat) by omega]
  exact ⟨e.trans (a _ _).1,f.trans (a _ _).2⟩

variable {u v : Bank} {p : Nat}

theorem Stable.cell (h : Stable u v p) (i : Int) (k : Nat) (l : k<272) :
    view p k (u i)≠view p k (v i) ↔ (u i).present≠(v i).present ∧ k=241 := by
  obtain ⟨a,b⟩ := h i
  by_cases e : (u i).present=(v i).present
  · have g : u i=v i := by
      calc
        u i = ⟨(u i).present,(u i).high⟩ := rfl
        _ = v i := by rw [e,a]
    simp [g]
  have y : v i=⟨(v i).present,(u i).high⟩ := by rw [a]
  have r : view p k (u i)=view p k (v i) ↔ (u i).present=(v i).present ∨ k≠241 := by
    rw [y]
    rcases b e with f|f
    · rw [f];exact rawSame _ _ _ ⟨k,l⟩
    rw [f];exact lateSame _ _ _ ⟨k,l⟩
  simp [Ne,r]

theorem Stable.changes (h : Stable u v p) (l : p≤16) (n : Nat) (j : Int) :
    let t := 17*n+p
    run (row u) t j≠run (row v) t j ↔
      ∃ i, (u i).present≠(v i).present ∧ j=pin i+↑t := by
  let t := 17*n+p
  let i := -((j-↑t)/272)
  let k := ((j-↑t)%272).toNat
  have e : j= -272*i+↑t+↑k := by unfold i k;omega
  have m : k<272 := by unfold k;omega
  have a : run (row u) t j=view p k (u i) := by
    conv => lhs;rhs;rw [e]
    exact read u n i p k (by omega)
  have b : run (row v) t j=view p k (v i) := by
    conv => lhs;rhs;rw [e]
    exact read v n i p k (by omega)
  dsimp only
  rw [a,b,h.cell _ _ m]
  constructor
  · rintro ⟨c,d⟩
    exact ⟨i,c,by unfold pin;change j=241-272*i+↑t;omega⟩
  rintro ⟨x,g,r⟩
  change j=241-272*x+↑t at r
  have q : i=x := by omega
  rw [q]
  exact ⟨g,by omega⟩

end Rule30.CyclicBank
