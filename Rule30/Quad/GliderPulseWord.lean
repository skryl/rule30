import Rule30.Quad.GliderFetchWord

/-! The twelve-bit pulse at absolute site −1757 cannot occur while
the sensor sees waiting material, even across a card boundary. -/
namespace Rule30.Quad.Glider.Pulse
open Ruler Packet Plan.Packed
open Tally (Card tile slot)

def signal (x : Row) (t : Nat) :=
  ∀ i : Fin 12, run x (t+i.val) (-1757)=(1521:Nat).testBit i.val

def seen (x : Row) := ∃ t,signal x t

variable {x : Row} {j : Int} {t a r : Nat}

/-- One bit per possible offset of the first sample minus 11. -/
private def fits (a : Nat) : Nat → Nat
  | 0 => ones 2524
  | d+1 =>
    let w := evolve a d >>> (11-d)
    fits a d &&& (if (1521:Nat).testBit d then w else w ^^^ ones 2524)

private theorem hit {k n : Nat} (e : k<2524) (d : n≤12)
    (w : ∀ i<n, (evolve a i).testBit (11-i+k)=(1521:Nat).testBit i) :
    (fits a n).testBit k=true := by
  induction n with
  | zero => simp [fits,e]
  | succ n ih =>
    have u := ih (by omega) (fun i hi => w i (by omega))
    rw [fits,Nat.testBit_and,u]
    have g := w n (by omega)
    cases h : (1521:Nat).testBit n <;> simp [h] at g ⊢ <;>
      simp [Nat.testBit_xor,Nat.testBit_shiftRight,g,e]

private def material (c : Card) (r : Nat) :=
  join 1 2524 (tile c r) (tile (.probe false false) r)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem check (c : Card) (r : Fin 46) :
    agree 22 (tile c r.val) (tile (.probe false false) r.val)=true ∧
    fits (material c r.val) 12=0 := by
  cases c with
  | probe a b => cases a <;> cases b <;> decide +revert +kernel
  | _ => decide +revert +kernel

private theorem avoid {c : Card} {width : Nat} (i : Fin 46)
    (m : Has (frame x t) j width (material c i.val))
    (l : j≤ -1757-↑t-11) (v : -1757-↑t-11<j+2524)
    (room : -1757-↑t+11<j+↑width) : ¬signal x t := by
  intro h
  let k := (-1757-↑t-11-j).toNat
  have z : k<2524 := by unfold k;omega
  have w : (fits (material c i.val) 12).testBit k=true := by
    apply hit z (by omega)
    intro d hd
    have g := after m d (m:=11-d+k+1) (by unfold k;omega) (11-d+k) (by omega)
    rw [←add,frame,show j+↑(11-d+k:Nat)+↑(t+d:Nat)= -1757 by unfold k;omega] at g
    exact g.trans (h ⟨d,hd⟩)
  rw [(check c i).2] at w
  simp at w

theorem absent {c u : Card} (a : Has (frame x t) j 2524 (tile c r))
    (b : Has (frame x t) (j+2524) 2524 (tile u r))
    (l : j≤ -1757-↑t-11) (v : -1757-↑t-11<j+2524) : ¬signal x t := by
  let i : Fin 46 := ⟨r%46,by omega⟩
  have eq : r%46=i.val%46 := by unfold i;simp
  rw [Tally.tile_eq eq] at a b
  have m : Has (frame x t) j 2546 (material c i.val) :=
    a.append (b.replace (by decide) (check u i).1)
  exact avoid i m l v (by omega)

theorem inside {c : Card} (a : Has (frame x t) j 2524 (tile c r))
    (l : j≤ -1757-↑t-11) (v : -1757-↑t+11<j+2524) : ¬signal x t := by
  let i : Fin 46 := ⟨r%46,by omega⟩
  have eq : r%46=i.val%46 := by unfold i;simp
  rw [Tally.tile_eq eq] at a
  have m : Has (frame x t) j 2524 (material c i.val) := by
    intro k hk
    have g := join_left (L:=1) (x:=tile c i.val) (y:=tile (.probe false false) i.val)
      (j:=0) (by decide) hk
    simpa [Plan.Packed.bit,material,a _ hk] using g
  exact avoid i m l (by omega) v

theorem waiting {s : Tally.Stream} (h : Tally.Bank (frame x t) j r s)
    (e : -1757-↑t+11<j) : ¬signal x t := by
  let k : Int := -1757-↑t-11
  let i := (j-1-k).toNat/2524
  by_cases small : i=0
  · exact inside (h i) (by unfold slot i k at *;omega) (by unfold slot;omega)
  have u : 1≤i := by omega
  have w : slot j (i-1)=slot j i+2524 := by unfold slot;omega
  have m := h (i-1)
  rw [w] at m
  exact absent (h i) m (by unfold slot i k;omega) (by unfold slot i k;omega)

end Rule30.Quad.Glider.Pulse
