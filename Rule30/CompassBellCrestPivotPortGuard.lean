import Rule30.CompassBellCrestPivotPortStage

/-!
The clock region at the end of the computation forces the central
part of the earlier rows. Its inverse loses a bounded number of sites
per tick. The six-cell word cannot occur anywhere in those phases.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Port
open Siren (sync)
open Buffer (field side loss phase anchor moves tight spanTime)

def Known (x : Row) (n u : Nat) :=
  ∀ i, Buffer.boundary n<i → i<side n u → x i=field n u i

variable {x : Row} {a b c : Bool} {t s n u : Nat}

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
      rw [show p-2=p-1-1 by omega,Siren.bit x,Siren.bit (field n (u+1)),eq _ (by omega) (by omega),f,g]
      rfl
    | succ k ih =>
      obtain ⟨r,s⟩ := ih (by omega)
      rw [show p-1-↑(k+1)=p-2-↑k by omega,show p-2-↑(k+1)=p-2-↑k-1 by omega]
      refine ⟨s,?_⟩
      rw [Siren.bit x,Siren.bit (field n (u+1)),eq _ (by omega) (by omega),s,
        show p-2-↑k+1=p-1-↑k by omega,r]
  have d := (down (p-2-i).toNat (by omega)).2
  rwa [show p-2-↑(p-2-i).toNat=i by omega] at d

def shift (x : Row) : Row := fun i => x (i-5)

theorem shift_step (x : Row) : step (shift x)=shift (step x) := by
  funext i
  unfold step shift
  rw [show i-1-5=i-5-1 by omega,show i+1-5=i-5+1 by omega]

theorem Final.previous (h : Final (run x t) a b n c) (u : Nat) (l : u≤t) :
    Known (shift (run x (t-u))) n u := by
  induction u with
  | zero =>
    intro i lo hi
    rw [Nat.sub_zero,shift,h.2 _ (by unfold side Buffer.center at hi;unfold center;omega),
      terminal,if_neg (by unfold Buffer.boundary Buffer.endTime at lo;unfold edge;omega)]
    rw [field,Int.natCast_zero,Int.sub_zero,show i-5-center n=i-Buffer.center n by
      unfold center Buffer.center;omega]
    rfl
  | succ u ih =>
    apply Known.previous
    rw [shift_step]
    have q := ih (by omega)
    rw [show t-u=t-(u+1)+1 by omega,run] at q
    exact q

theorem noTag : ∀ a : Fin 17, ∀ i : Fin 26,
    ¬∀ b : Fin 6, lane false a.val (↑i.val+↑b.val)=mark.testBit b.val := by
  decide +kernel

theorem Final.quiet (h : Final (run x t) a b n c) (m : 11*t+40≤10*n) (l : s<t) :
    ¬detector.fires (run x s) := by
  rw [fires]
  intro bad
  let u := t-s
  have q := h.previous u (by unfold u;omega)
  rw [show t-u=s by unfold u;omega] at q
  let j := -9-(Buffer.center n-↑u)
  apply noTag ⟨phase u%17,by omega⟩ ⟨(j%26).toNat,by omega⟩
  intro r
  have f := bad r.val r.isLt
  have d := (tight u).1
  have e := q (-9+↑r.val) (by unfold Buffer.boundary Buffer.endTime spanTime;omega)
    (by unfold side Buffer.center;unfold u at *;omega)
  rw [shift,field,lane] at e
  rw [Ruler.frame,show (-14:Int)-↑s+↑r.val+↑s= -9+↑r.val-5 by omega,e] at f
  dsimp only [lane]
  rw [clock_mod,show (↑(j%26).toNat+↑r.val:Int)%26=
      (-9+↑r.val-(Buffer.center n-↑u))%26 by unfold j;omega]
  exact f

end Rule30.HiddenTile.Difference.Pivot.Port
