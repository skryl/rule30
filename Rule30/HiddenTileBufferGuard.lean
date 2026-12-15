import Rule30.HiddenTileBufferSync

/-! The receiver sees only the periodic region during the whole
sequence of commands. There is no timed enabling of the detector. -/
namespace Rule30.HiddenTile.Buffer
open Siren (sync bit)
open Register (detector)

variable {x : Row} {t s n u : Nat} {e : Bool}

theorem Known.previous (h : Known (step x) n u) : Known x n (u+1) := by
  intro i lo hi
  let p := side n (u+1)+1
  have a : p+2<side n u := by
    have := (tight u).2
    unfold p side
    omega
  have b : i<p-1 := by unfold p;omega
  obtain ⟨z,v,w⟩ := anchor n u
  have f := sync x p ((h _ (by omega) (by omega)).trans z)
    ((h _ (by omega) (by omega)).trans v) ((h _ (by omega) (by omega)).trans w)
  have g := sync (field n (u+1)) p ((moves _ _ _).symm.trans z)
    ((moves _ _ _).symm.trans v) ((moves _ _ _).symm.trans w)
  have eq (j : Int) (l : i≤j) (r : j≤p) : step x j=step (field n (u+1)) j :=
    (h _ (by omega) (by omega)).trans (moves _ _ _)
  have down (k : Nat) (l : i≤p-2-↑k) :
      x (p-1-↑k)=field n (u+1) (p-1-↑k) ∧
      x (p-2-↑k)=field n (u+1) (p-2-↑k) := by
    induction k with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      refine ⟨f.trans g.symm,?_⟩
      rw [show p-2=p-1-1 by omega,bit x,bit (field n (u+1)),eq _ (by omega) (by omega),f,g]
      rfl
    | succ k ih =>
      obtain ⟨r,s⟩ := ih (by omega)
      rw [show p-1-↑(k+1)=p-2-↑k by omega,show p-2-↑(k+1)=p-2-↑k-1 by omega]
      refine ⟨s,?_⟩
      rw [bit x,bit (field n (u+1)),eq _ (by omega) (by omega),s,
        show p-2-↑k+1=p-1-↑k by omega,r]
  have d := (down (p-2-i).toNat (by omega)).2
  rwa [show p-2-↑(p-2-i).toNat=i by omega] at d

theorem Final.previous (h : Final (run x t) n e) (u : Nat) (l : u≤t) :
    Known (run x (t-u)) n u := by
  induction u with
  | zero =>
    intro i lo hi
    rw [Nat.sub_zero,h.2 _ (by unfold side at hi;omega),terminal,if_neg (by omega)]
    rw [field,Int.natCast_zero,Int.sub_zero]
    rfl
  | succ u ih =>
    apply Known.previous
    have q := ih (by omega)
    rw [show t-u=t-(u+1)+1 by omega,run] at q
    exact q

theorem noTag : ∀ a : Fin 17, ∀ i : Fin 26,
    ¬∀ b : Fin 13, lane false a.val (↑i.val+↑b.val)=Pace.mark.testBit b.val := by
  decide +kernel

theorem Final.quiet (h : Final (run x t) n e) (m : 11*t+40≤10*n) (l : s<t) :
    ¬detector.fires (run x s) := by
  intro bad
  have r := secondTag bad
  let u := t-s
  have q := h.previous u (by unfold u;omega)
  rw [show t-u=s by unfold u;omega] at q
  let j := -162-(center n-↑u)
  apply noTag ⟨phase u%17,by omega⟩ ⟨(j%26).toNat,by omega⟩
  intro b
  have f := r b.val b.isLt
  have d := (tight u).1
  rw [Ruler.frame,show (-162:Int)-↑s+↑b.val+↑s= -162+↑b.val by omega,
    q _ (by unfold boundary endTime spanTime;omega)
      (by unfold side center;unfold u at *;omega),field,lane] at f
  dsimp only [lane]
  rw [clock_mod,show (↑(j%26).toNat+↑b.val:Int)%26=
      (-162+↑b.val-(center n-↑u))%26 by unfold j;omega]
  exact f

end Rule30.HiddenTile.Buffer
