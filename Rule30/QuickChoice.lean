import Rule30.QuickDecision
import Rule30.QuickTransfer

/-!
The programmed output chooses the location of recurring data transfers.
All positions are physical sites on one ordinary run.
-/
namespace Rule30.Quick.Route

def CopyAt (x : Row) (w : Bool) (t : Nat) :=
  let j : Int := spot w
  let b := run x t (j+4)
  run x (t+4) (j+2)=b ∧ (beacon w).fires (run x (t+6)) ∧
    run x (t+8) (j+1)=b ∧ run x (t+8) (j+2)=b

variable {x : Row} {w : Bool} {s : Nat}

theorem Mounted.copies (p : Mounted x w s) (r : Ready s) (n : Nat) :
    ∃ i, n≤i ∧ i<n+17 ∧ CopyAt x w (8*i) := by
  obtain ⟨i,l,u,y⟩ := r.recurring n
  obtain ⟨a,b,c,d,_⟩ := y
  rw [←run_add] at a b c d
  refine ⟨i,l,u,?_⟩
  unfold CopyAt
  dsimp only
  rw [p.play,p.play,p.sum r,p.play,p.play]
  exact ⟨a,b,c,d⟩

theorem copies (w a b : Bool) (u n : Nat) :
    ∃ i, n≤i ∧ i<n+17 ∧ CopyAt (initial w a b u) w (37+8*i) := by
  have p := prepared w a b u
  obtain ⟨i,l,h,e⟩ := p.mount.copies p.ready n
  exact ⟨i,l,h,by simpa only [CopyAt,←run_add,Nat.add_assoc,initial] using e⟩

namespace Decision

theorem copies (g : Fin 16) (a b : Bool) (u n : Nat) :
    ∃ i, n≤i ∧ i<n+17 ∧ CopyAt (initial g a b u) (value g a b) (57+8*i) := by
  obtain ⟨p,r⟩ := mounted g a b u
  obtain ⟨i,l,h,e⟩ := p.copies r n
  exact ⟨i,l,h,by simpa only [CopyAt,←run_add,Nat.add_assoc] using e⟩

theorem feedback (g : Fin 16) (a b : Bool) (u n : Nat) :
    let j : Int := spot (value g a b)
    let y := run (initial g a b u) (57+8*n)
    let z := run (initial g a b u) (57+8*(n+1))
    z (j+1)=nand (y (j+1)) (!y (j+3) && !y (j+4) && y (j+5)) ∧ z (j+2)=z (j+1) := by
  obtain ⟨p,r⟩ := mounted g a b u
  dsimp only
  rw [run_add,run_add _ 57,p.play,p.play,p.play,p.play,p.play,p.play]
  exact r.cascade n

/-- After a transfer, the following NAND actually takes the transported
bit as one input. The other input is read from that later physical row. -/
theorem reuse (g : Fin 16) (a b : Bool) (u n : Nat) :
    let x := initial g a b u
    let w := value g a b
    let j : Int := spot w
    ∃ i, n≤i ∧ i<n+17 ∧ CopyAt x w (57+8*i) ∧
      let t := 57+8*i
      let y := run x (t+8)
      run x (t+16) (j+1)=nand (run x t (j+4)) (!y (j+3) && !y (j+4) && y (j+5)) := by
  obtain ⟨i,p,q,h⟩ := copies g a b u n
  refine ⟨i,p,q,h,?_⟩
  have step := (feedback g a b u (i+1)).1
  rw [show 57+8*(i+1+1)=57+8*i+16 by omega,show 57+8*(i+1)=57+8*i+8 by omega,
    h.2.2.1] at step
  exact step

theorem separates (g : Fin 16) (a b : Bool) (u : Nat) (v : Bool) :
    ((beacon v).eventually (initial g a b u) ↔ v=value g a b) ∧
    (v=value g a b → ∀ n, ∃ i, n≤i ∧ i<n+17 ∧ CopyAt (initial g a b u) v (57+8*i)) ∧
    (v=value g a b → ∀ n, ∃ i, n≤i ∧ i<n+9 ∧
      ¬(beacon v).fires (run (initial g a b u) (57+(8*i+6)))) := by
  refine ⟨accepts _ _ _ _ _,?_,?_⟩
  · intro e n;rw [e];exact copies _ _ _ _ _
  intro e n;rw [e];exact (ongoing g a b u n).2

end Decision
end Rule30.Quick.Route
