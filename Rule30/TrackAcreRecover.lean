import Rule30.TrackAcreSteps

/-! Uniqueness of the four proposed bits by left permutivity.
Only the fixed flank and the four-bit output are used. -/
namespace Rule30.TrackAcre
open Packet
set_option Elab.async false

private theorem recover (x y : Row) (h : ∀j,0≤j → x j=y j)
    (p : ∀j,-4≤j → j<0 → run x 39 (j+39)=run y 39 (j+39)) :
    ∀j,-4≤j → x j=y j := by
  have q (n : Nat) (e : n≤4) : ∀j,-↑n≤j → x j=y j := by
    induction n with
    | zero => intro j l;exact h j (by omega)
    | succ n ih =>
      intro j l
      by_cases g : -↑n≤j
      · exact ih (by omega) j g
      have r := finite_edge x y j (fun k f _ => ih (by omega) k (by omega))
      rw [p j (by omega) (by omega),Bool.xor_self] at r
      exact (show ∀a b : Bool,false=(a ^^ b) → a=b by decide) _ _ r
  exact q 4 (by decide)

theorem known (m : Nat) (a : Bool) (h : m≤290) :
    Has (vista m a) (-4) 4 (nibble m a) := by
  induction m with
  | zero => exact nibble_head _
  | succ m ih =>
    let y := vista (m+1) a
    let x : Row := fun j => if j<0 then (nibble (m+1) a).testBit (j+4).toNat else y j
    have u : Has x (-4) 4 (nibble (m+1) a) := by
      intro i e
      unfold x
      rw [if_pos (by omega),show ((-4:Int)+i+4).toNat=i by omega]
    have t : Has x (-4+↑(4:Nat)) 78 (fragment (m+1)) := by
      rw [show (-4:Int)+↑(4:Nat)=0 by omega]
      intro i e
      unfold x
      rw [if_neg (by omega)]
      exact east_bits m a i e
    have w : Has (run x 39) 35 4 (nibble m a) :=
      ((u.append t).after (m:=4) 39 (by decide)).replace (by decide) (forward ⟨m,h⟩ a)
    have f : ∀j,-4≤j → j<0 → run x 39 (j+39)=run y 39 (j+39) := by
      intro j l r
      have p := w (j+4).toNat (by omega)
      have d := ih (by omega) (j+4).toNat (by omega)
      rw [d,show (35:Int)+↑(j+4).toNat=j+39 by omega,
        show (-4:Int)+↑(j+4).toNat=j by omega] at p
      exact p.symm.trans (retract m a j r).symm
    intro i k
    exact (u i k).trans (recover x y (fun _ g => if_neg (by omega)) f _ (by omega))

theorem anchor (i : Nat) (a : Bool) (j : Nat) (h : j<4) :
    (nibble (if i=0 then 5 else 290) a).testBit j=
      sheet (5*index i) a (origin i-3+j) := by
  have g (m : Nat) : near m a (3-j)=sheet m a (-57*↑m-4+j) := by
    rw [near,vista,if_pos (by omega),show (-1:Int)-↑(3-j)-57*↑m= -57*↑m-4+j by omega]
  have e (m : Nat) (l : m≤290) : (nibble m a).testBit j=near m a (3-j) := by
    rw [known m a l _ h,near,show (-4:Int)+↑j= -1-↑(3-j) by omega]
  rw [e _ (by split <;> omega)]
  have t := g (5*index i)
  rw [show (-57:Int)*↑(5*index i:Nat)-4+j=origin i-3+j by unfold origin;omega] at t
  rw [←t]
  cases i with
  | zero => rfl
  | succ i => rw [if_neg (by omega),recurrence _ _ _ (by omega)]

end Rule30.TrackAcre
