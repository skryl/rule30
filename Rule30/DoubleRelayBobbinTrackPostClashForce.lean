import Rule30.DoubleRelayBobbinTrackPostBellResult

/-! Two consecutive sensor columns reveal an entire western interval.
If it lies on a periodic exterior then a sufficiently long stationary
return forces every earlier bit of the initial row on that exterior. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open HiddenTile.Birch (Exterior)
open Diagonal.Packets.Spatial
open Diagonal.Packets.Ground (right)
set_option Elab.async false

variable {x y : Row} {a p L E : Nat} {d : Int}

def Pair (x y : Row) (d : Int) (n : Nat) :=
  ∀t≤n,run x t d=run y t d ∧ run x t (d+1)=run y t (d+1)

/-- The first L ticks of adjacent columns determine L+1 initial cells. -/
theorem previous (h : Pair x y d L) (i : Int) (lo : d-↑L≤i) (hi : i≤d) : x i=y i := by
  induction L generalizing d with
  | zero =>
    rw [show i=d by omega]
    exact (h 0 (by omega)).1
  | succ L ih =>
    by_cases e : i=d
    · exact e ▸ (h 0 (by omega)).1
    apply ih (d:=d-1) _ (by omega) (by omega)
    intro t l
    have u := (h (t+1) (by omega)).1
    rw [run,run,Rule30.step,Rule30.step,localRule,localRule,(h t (by omega)).1,(h t (by omega)).2] at u
    rw [Int.sub_add_cancel]
    exact ⟨(Bool.xor_left_inj.mp u),(h t (by omega)).1⟩

theorem determined (g : TrackChime.Cycle.Active (run x E) 17036) :
    Determined x (-1-↑(E+17036 : Nat)) (2*(E+17036)) := by
  apply determines (s:=E) (d:=17036) (by decide) (by omega)
  intro i l
  rw [right,right,run_add,show i+↑(17036:Nat)+↑E=i+↑(E+17036:Nat) by omega]
  exact g.west _ (by omega)

theorem force (g : Determined x (-1-↑E) (2*E)) (h : Exterior y a p) (pos : 0<p)
    (small : a+p+2*E+1≤L) (wide : -↑L+↑p+2*↑E≤d)
    (e : ∀j : Int,-↑L≤j → j≤d → x j=y j) :
    ∀j : Int,j≤d → x j=y j := by
  have shift (j : Int) (l : j≤ -1-↑a-↑p) : y j=y (j+↑p) := by
    have f := h (-1-j-↑a-↑p).toNat
    rw [show (-1:Int)-↑(a+(-1-j-↑a-↑p).toNat+p)=j by omega,
      show (-1:Int)-↑(a+(-1-j-↑a-↑p).toNat:Nat)=j+↑p by omega] at f
    exact f
  have v (r : Nat) : ∀j : Int,-↑L-↑r≤j → j≤d → x j=y j := by
    induction r with
    | zero => simpa using e
    | succ r ih =>
      intro j l u
      by_cases b : -↑L-↑r≤j
      · exact ih _ b u
      have z : x j=x (j+↑p) := by
        apply g _ (by omega) _ (by omega)
        intro k p₀ p₁
        rw [ih _ (by omega) (by omega),ih (j+↑p+↑k) (by omega) (by omega),
          shift (j+↑k) (by omega),show j+↑k+↑p=j+↑p+↑k by omega]
      rw [z,ih _ (by omega) (by omega),←shift j (by omega)]
  exact fun j u => v (-j).toNat j (by omega) u

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
