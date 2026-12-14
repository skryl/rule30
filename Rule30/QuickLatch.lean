import Rule30.QuickArray

/-!
A prefix calculation mounts the selected clock in 21 ticks.
Arbitrarily long subsequent calculations can use finite truncations
of the new right side, even when that side is infinite.
-/
namespace Rule30.Quick.Priority

theorem window {x y : Row} {b n : Int} (h : ∀ i≤n, x (b+i)=y i)
    (t : Nat) (i : Int) (hi : i+t≤n) : run x t (b+i)=run y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,step,step,show b+i-1=b+(i-1) by omega,show b+i+1=b+(i+1) by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def seed := 0x193264c99b2

theorem warm : Route.Warm seed true 21 := by decide +kernel

variable {f : Nat → Bool} {k : Nat}

theorem First.near (h : First f k) : ∀ i≤(42:Int),
    wire f (↑(base k)+i)=Watched.state 0 seed i := by
  intro i hi
  have untouched (p : i≠8) : wire f (↑(base k)+i)=Watched.wall 0 i := by
    have r : Watched.wall 0 (↑(base k)+i)=Watched.wall 0 i := by
      rw [Watched.wall,Watched.wall,show (↑(base k)+i)%7=i%7 by unfold base;omega]
    by_cases t : ∀ j, ↑(base k)+i≠↑(site j)
    · exact (plain _ _ t).trans r
    obtain ⟨j,u⟩ := Classical.not_forall.mp t
    have a : ↑(base k)+i=↑(site j) := Classical.byContradiction u
    have b : j<k := by unfold site base at a;omega
    rw [←r,a,input,unused,h.2 j b]
  by_cases lo : i≤0
  · rw [Watched.left _ _ lo,untouched (by omega)]
  by_cases e : i=8
  · rw [e,show (↑(base k):Int)+8=↑(site k) by unfold site;omega,input,h.1];rfl
  have u : ∀ j : Fin 42, j.val≠7 →
      Watched.wall 0 (1+↑j.val)=seed.testBit j.val := by decide +kernel
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [untouched e,Watched.right]
  exact u ⟨j,by omega⟩ (by dsimp;omega)

theorem First.start (h : First f k) (t : Nat) (ht : t≤21) (i : Int) (hi : i≤21) :
    run (wire f) t (↑(base k)+i)=Watched.state t (Route.sweep seed t) i := by
  rw [window h.near t _ (by omega),warm.run t ht]

def Clocked (x : Row) (j : Int) :=
  (∀ i≤(0:Int), x (j+i)=wall 0 (-i).toNat) ∧
    x (j+2)=x (j+1) ∧ (x (j+1)=false → x (j+3)=false)

theorem First.clocked (h : First f k) : Clocked (run (wire f) 21) (site k) := by
  let z := Route.memoryAt seed true 21
  have r : Ready z := warm.2.2
  have a (i : Int) (hi : i≤3) : run (wire f) 21 (↑(site k)+i)=row z i := by
    rw [show (↑(site k):Int)+i=↑(base k)+(↑(Route.spot true)+i) by
      unfold site;change (↑(base k+8:Nat):Int)+i=↑(base k)+((8:Int)+i);omega,
      window h.near _ _ (by change (8:Int)+i+21≤42;omega)]
    exact warm.mount (by decide) i
  refine ⟨fun i hi => (a i (by omega)).trans (left _ _ hi),?_⟩
  rw [a 1 (by decide),a 2 (by decide),a 3 (by decide)]
  exact r

variable {x : Row} {j : Int}

theorem Clocked.model (p : Clocked x j) (T : Nat) :
    ∃ z, Ready z ∧ ∀ t≤T, ∀ i≤(5:Int), run x t (j+i)=run (row z) t i := by
  let u := List.ofFn (fun i : Fin (T+5) => x (j+(1+↑i.val)))
  let z := Watched.pack u
  have e : ∀ i≤(↑T+5:Int), x (j+i)=row z i := by
    intro i hi
    by_cases a : i≤0
    · exact (p.1 i a).trans (left _ _ a).symm
    obtain ⟨b,rfl⟩ : ∃ b : Nat,i=1+↑b := ⟨(i-1).toNat,by omega⟩
    rw [row,right,show z=Watched.pack u from rfl,Watched.pack_bit,
      List.getElem?_eq_getElem (by simp [u]; omega)]
    simp only [u,List.getElem_ofFn,Option.getD_some]
  refine ⟨z,?_,fun t ht i hi => window e _ _ (by omega)⟩
  have a := p.2
  rw [e 1 (by omega),e 2 (by omega),e 3 (by omega)] at a
  exact a

theorem First.model (h : First f k) (T : Nat) :
    ∃ z, Ready z ∧ ∀ t≤T, ∀ i≤(5:Int),
      run (wire f) (21+t) (↑(site k)+i)=run (row z) t i := by
  simpa only [←run_add] using h.clocked.model T

theorem First.left (h : First f k) (t : Nat) (i : Int) (hi : i≤0) :
    run (wire f) (21+t) (↑(site k)+i)=wall (t%8) (-i).toNat := by
  obtain ⟨z,r,e⟩ := h.model t
  rw [e _ (by omega) _ (by omega)]
  have a := r.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at a
  rw [a,Quick.left _ _ hi]

end Rule30.Quick.Priority
