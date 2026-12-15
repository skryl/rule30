import Rule30.HiddenTileLarchLead

/-! Every installation has the same initial western data, through
site zero. These receiver bits carry
no bound on the eventual number of missed revolutions. -/
namespace Rule30.HiddenTile.Larch
open Ruler (frame)

structure Fixed (x : Row) (w : Nat) : Prop where
  before : ∀t≤12965,∀i,-1≤i → i≤0 → frame x t i=base t i
  after : Ready (frame x 12965) w

def date (w k : Nat) := 12965+trial w k
def contact (w k : Nat) (b : Bool) := date w (epoch k b)
def arrival (r : Nat → Row) (t : Nat) :=
  r t (↑t-1)≠base t (-1) ∧ ∀u<t,r u (↑u-1)=base u (-1)
def aperture (r : Nat → Row) (w k : Nat) :=
  Fir.view (r (date w k)) (date w k)

variable {x y : Row} {b : Bool} {w k : Nat}

theorem fixed (l : 2≤w) (k : Nat) (b : Bool) : Fixed (board w k b) w := by
  have g := installed w k b
  have a := g.send.1.ready
  rw [home] at a
  exact ⟨fun _ p _ h u => g.before l p h u,a⟩

theorem Fixed.same (a : Fixed x w) (b : Fixed y w) (i : Int)
    (l : -↑w≤i) (u : i≤0) : x i=y i := by
  have f (m t : Nat) (h : m+t=12965) :
      ∀j,-↑w≤j → j≤0 → frame x t j=frame y t j := by
    induction m generalizing t with
    | zero =>
      rw [show t=12965 by omega]
      intro j p q
      by_cases v : j< -1
      · exact (a.after _ p v).trans (b.after _ p v).symm
      exact (a.before _ (by omega) _ (by omega) q).trans (b.before _ (by omega) _ (by omega) q).symm
    | succ m ih =>
      have d (v : Nat) (p : -↑w≤ -(v:Int)) : frame x t (-↑v)=frame y t (-↑v) := by
        induction v using Nat.strongRecOn with
        | ind v small =>
          by_cases r : v<2
          · exact (a.before _ (by omega) _ (by omega) (by omega)).trans
              (b.before _ (by omega) _ (by omega) (by omega)).symm
          have g := ih (t+1) (by omega) (-↑v) p (by omega)
          rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,
            show -(v:Int)+1= -↑(v-1:Nat) by omega,show -(v:Int)+2= -↑(v-2:Nat) by omega,
            small (v-1) (by omega) (by omega),small (v-2) (by omega) (by omega)] at g
          exact (by decide : ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b) _ _ _ g
      intro j p q
      rw [show j= -↑(-j).toNat by omega]
      exact d _ (by omega)
  have z := f 12965 0 rfl i l u
  rwa [Ruler.origin,Ruler.origin] at z

theorem shared (l : 2≤w) (k j : Nat) (a b : Bool) (i : Int) (u : i≤0) :
    board w k a i=board w j b i := by
  by_cases h : -↑w≤i
  · exact (fixed l k a).same (fixed l j b) _ h u
  rw [board,board,Encoding.row,Encoding.row]
  simp only [code,if_pos (show i< -↑w by omega)]

end Rule30.HiddenTile.Larch
