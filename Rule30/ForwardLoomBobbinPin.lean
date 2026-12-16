import Rule30.ForwardLoomBobbinWrite

/-! The fourth bit of the generated word has a persistent direct
representative. It is x7 on every intervening return. One change
at any of these returns changes Y into Z while retaining all
older and newer records and the remaining control. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Holly (data)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)

def base (d r : Nat) := stride*(span d*(2*r))
def atPin (d l : Nat) := stride*(span d+l)
def pin (d r l : Nat) := base d r+atPin d l
def high (x : Row) : Row := fun j => if j=7 then true else x j
def patch (x : Row) (d r l : Nat) := high (run x (pin d r l))
def test (x : Row) (d r l t : Nat) :=
  if t<pin d r l then run x t else run (patch x d r l) (t-pin d r l)
def vertical (z : Nat → Row) (t : Nat) := ∀u,u<4096 → z (t+u) sensor=beat 0 u

variable {x y : Row} {d l : Nat}

theorem age (d r l : Nat) :
    track d .x (span d*(2*r)+(span d+l))=track d .y l := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.zero_add,lap];rfl
  | succ r ih =>
    rw [show span d*(2*(r+1))+(span d+l)=
        span d+(span d+(span d*(2*r)+(span d+l))) by
      rw [show 2*(r+1)=2*r+2 by omega,Nat.mul_add];omega,lap,lap]
    exact ih

theorem sameAge (d r l : Nat) (a : l≤pads d) :
    (span d*(2*r)+(span d+l))%span d=l := by
  rw [Nat.mul_add_mod,Nat.add_mod_left,Nat.mod_eq_of_lt (by unfold span;omega)]

theorem daughter (d r l : Nat) (a : l≤pads d) :
    line source (seed d .x) (5*(span d*(2*r)+(span d+l)))=caps d l ++ Y ++ copies P l ∧
    line source (seed d .w) (5*(span d+l))=caps d l ++ Z ++ copies P l := by
  have h : l<span d := by unfold span;omega
  rw [exact,exact,sameAge d r l a,age,Nat.add_mod_left,Nat.mod_eq_of_lt h,
    lap,early (by decide) h,early (by decide) h]
  exact ⟨rfl,rfl⟩

theorem bitIndex (d l : Nat) :
    (caps d l).length+3=5*(pads d-l)+3 := by rw [caps,copies.length];rfl

theorem one (x : Row) (j : Int) (u : j≠7) : high x j=x j := if_neg u

theorem change {n : Nat} (g : Aligned x (feed d) n 3) :
    x 7=false ∧ Aligned (high x) (feed d) n 0 := by
  constructor
  · exact (g.word 7 (by decide)).symm
  constructor
  · intro j l
    rw [one _ _ (by omega),g.base _ l]
  intro j h
  change j<8 at h
  have e : ∀r : Fin 8,(data 0).testBit r.val=
      (if (0:Int)+↑r.val=7 then true else (data 3).testBit r.val) := by decide
  rw [high,e ⟨j,h⟩]
  rw [g.word j (by change j<10;omega)]

theorem Ready.reset (g : Ready x d .x) (r : Nat) : Ready (run x (base d r)) d .x := by
  induction r with
  | zero => rw [base,Nat.mul_zero,Nat.mul_zero];exact g
  | succ r ih =>
    rw [show base d (r+1)=base d r+stride*span d+stride*span d by
      unfold base stride;rw [show 2*(r+1)=2*r+2 by omega,Nat.mul_add,Nat.mul_add];omega,
      run_add,run_add]
    exact ih.lap.lap

theorem Ready.held (g : Ready x d .x) (r : Nat) (a : l≤pads d) :
    Aligned (run x (pin d r l)) (feed d) (7*(span d+l)) 3 := by
  have h := (g.reset r).after (span d+l)
  rw [Bobbin.lap,early (by decide) (by unfold span;omega),←run_add] at h
  exact h

theorem Ready.raised (g : Ready x d .w) (a : l≤pads d) :
    Aligned (run x (atPin d l)) (feed d) (7*(span d+l)) 0 := by
  have h := g.after (span d+l)
  rw [Bobbin.lap,early (by decide) (by unfold span;omega)] at h
  exact h

theorem Ready.exchange (g : Ready x d .x) (r : Nat) (a : l≤pads d) :
    run x (pin d r l) 7=false ∧ Aligned (patch x d r l) (feed d) (7*(span d+l)) 0 :=
  change (g.held r a)

theorem Ready.context (g : Ready x d .x) (h : Ready y d .w) (r : Nat) (a : l≤pads d) :
    shows (run x (pin d r l)) (code .y) ∧ shows (patch x d r l) (code .z) ∧
    run y (atPin d l) 7=true :=
  ⟨(observed (g.held r a) _).mpr rfl,(observed (g.exchange r a).2 _).mpr rfl,
    ((h.raised a).word 7 (by decide)).symm⟩

end Rule30.ForwardLoom.Bobbin
