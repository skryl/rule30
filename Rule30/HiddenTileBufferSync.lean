import Rule30.HiddenTileBufferRead

/-! Reconstruct part of the long middle region from a future
row. Each of the seventeen phases has a nearby 010. This
bounds the loss on the eastern side over a whole clock cycle. -/
namespace Rule30.HiddenTile.Buffer
open Siren (sync bit)

def cost : Nat → Nat
  | 0 => 24 | 1 => 34 | 2 => 40 | 3 => 52 | 4 => 66
  | 5 => 70 | 6 => 82 | 7 => 94 | 8 => 97 | 9 => 101
  | 10 => 113 | 11 => 136 | 12 => 139 | 13 => 143
  | 14 => 148 | 15 => 154 | _ => 158

def loss (u : Nat) := 156*(u/17)+cost (u%17)
def phase (u : Nat) := 17-u%17
def side (n u : Nat) := center n-↑u-↑(loss u)
def field (n u : Nat) : Row := fun i => lane false (phase u) (i-(center n-↑u))
def Known (x : Row) (n u : Nat) := ∀ i, boundary n≤i → i<side n u → x i=field n u i

theorem phaseCheck : ∀ u : Fin 17,
    loss u.val≤10*u.val+28 ∧ loss u.val+3≤loss (u.val+1) ∧
    lane false (phase u.val) (-↑(loss (u.val+1)))=false ∧
    lane false (phase u.val) (-↑(loss (u.val+1))+1)=true ∧
    lane false (phase u.val) (-↑(loss (u.val+1))+2)=false := by decide +kernel

theorem split (u : Nat) :
    loss u=156*(u/17)+loss (u%17) ∧
    loss (u+1)=156*(u/17)+loss (u%17+1) := by
  unfold loss
  rw [Nat.mod_mod,show (u%17+1)%17=(u+1)%17 by omega]
  omega

theorem tight (u : Nat) : loss u≤10*u+28 ∧ loss u+3≤loss (u+1) := by
  obtain ⟨z,y,_⟩ := phaseCheck ⟨u%17,by omega⟩
  dsimp only at z y
  have := split u
  omega

theorem anchor (n u : Nat) :
    let p := side n (u+1)+1
    field n u p=false ∧ field n u (p+1)=true ∧ field n u (p+2)=false := by
  obtain ⟨_,_,e,f,g⟩ := phaseCheck ⟨u%17,by omega⟩
  dsimp only [field,side,lane,phase] at *
  rw [Nat.mod_mod] at e f g
  have a (i : Int) :
      (center n-↑(u+1)-↑(loss (u+1))+1+i-(center n-↑u))%26=
        (-↑(loss (u%17+1))+i)%26 := by
    have h := (split u).2
    omega
  refine ⟨?_,?_,?_⟩
  · have s := a 0
    simp only [Int.add_zero] at s
    rw [s];exact e
  · rw [a];exact f
  rw [a];exact g

theorem moves (n u : Nat) (i : Int) : field n u i=step (field n (u+1)) i := by
  unfold field step
  calc
    _ = lane false (phase (u+1)+1) (i-(center n-↑u)) := by
      unfold lane clock phase
      rw [show (17-u%17)%17=(17-(u+1)%17+1)%17 by omega]
    _ = _ := by
      rw [lane_next]
      congr 2 <;> omega

end Rule30.HiddenTile.Buffer
