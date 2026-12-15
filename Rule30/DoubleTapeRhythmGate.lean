import Rule30.DoubleTapeRhythm

/-! A stationary autonomous three-input multiplexer. The result and
its complement are actual cells. Every seven consecutive evaluations
produce both values. The current selector and both data bits remain
free at installation, at any placement, and on any later reentry. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Center (word_bit)
open Center.Reverse (word short)
open Ruler
set_option Elab.async false

def signal (x : Row) (a : Int) (k : Nat) := run x (11*k+5) (a+8)
def pins (x : Row) (a : Int) (k : Nat) := state (run x (11*k)) a

variable {x : Row} {a : Int}

private theorem table (v : Fin 32) :
    let z := 302 ||| (v.val <<< 9)
    (evolve z 4).testBit 5=(!selected v.val) ∧
    (evolve z 5).testBit 3=selected v.val ∧
    (evolve z 6).testBit 1=(!selected v.val) := by
  decide +revert +kernel

theorem Core.write (h : Core x a) :
    run x 4 (a+9)=(!data x a) ∧ run x 5 (a+8)=data x a ∧
    run x 6 (a+7)=(!data x a) := by
  let z := 302 ||| (state x a <<< 9)
  let y : Row := fun i => z.testBit (i-a).toNat
  have p : Packed y a z := by
    intro i
    unfold y
    rw [show (a+i-a).toNat=i by omega]
  have top : Fits x (a+↑(9:Nat)) 5 (state x a) :=
    fun _ hi => (word_bit _ _ hi).symm
  have low : Fits x a 14 z := h.2.join top (by decide)
  have cone (t i : Nat) (hi : i+2*t<14) :
      run x t (a+i+t)=(evolve z t).testBit i := by
    rw [←p.after]
    change frame x t (a+i)=_
    apply light_cone
    intro j lo top
    have eq := (low (j-a).toNat (by omega)).trans (p (j-a).toNat).symm
    rwa [show a+↑(j-a).toNat=j by omega] at eq
  have f := table ⟨state x a,state.small ..⟩
  dsimp only at f
  rw [state.data] at f
  rw [show a+9=a+↑(5:Nat)+↑(4:Nat) by omega,
    show a+8=a+↑(3:Nat)+↑(5:Nat) by omega,
    show a+7=a+↑(1:Nat)+↑(6:Nat) by omega,
    cone 4 5 (by decide),cone 5 3 (by decide),cone 6 1 (by decide)]
  exact f

theorem Core.mux (h : Core x a) (k : Nat) :
    let y := run x (11*k)
    signal x a k=select (y (a+9)) (y (a+10)) (y (a+11)) ∧
    run x (11*k+4) (a+9)=(!signal x a k) ∧
    run x (11*k+6) (a+7)=(!signal x a k) := by
  obtain ⟨u,v,w⟩ := (h.hold k).write
  rw [signal,run_add,run_add,run_add,v]
  exact ⟨rfl,u,w⟩

theorem Core.input (h : Core x a) (k : Nat) :
    selected (pins x a k)=signal x a k := by
  rw [pins,state.data]
  exact (h.mux k).1.symm

theorem Core.progress (h : Core x a) (k : Nat) :
    pins x a k%16≠pins x a (k+1)%16 ∧
    (signal x a k=signal x a (k+1) → rank (pins x a (k+1))<rank (pins x a k)) := by
  rw [←h.input,←h.input (k+1),pins,pins,Nat.mul_succ,run_add]
  exact edge ⟨_,state.small ..⟩ ⟨_,state.small ..⟩ (h.hold k).cycle.2

theorem Core.bound (h : Core x a) (k : Nat) :
    0<rank (pins x a k) ∧
    rank (pins x a k)≤(if signal x a k then 2 else 6) := by
  rw [←h.input]
  exact bounded ⟨_,state.small ..⟩

/-- This is a bound from every start, independent of previous
events, upper continuation and elapsed time. -/
theorem Core.pulse (h : Core x a) (k : Nat) (b : Bool) :
    ∃ j, k≤j ∧ j≤k+(if b then 6 else 2) ∧ signal x a j=b := by
  apply Classical.byContradiction
  intro never
  let n := if b then 6 else 2
  have eq (j : Nat) (lo : k≤j) (hi : j≤k+n) : signal x a j=(!b) := by
    have ne : signal x a j≠b := fun e => never ⟨j,lo,hi,e⟩
    cases w : signal x a j <;> cases b <;> simp_all
  have start : rank (pins x a k)≤n := by
    have g := (h.bound k).2
    rw [eq k (by omega) (by omega)] at g
    cases b <;> exact g
  have desc (r : Nat) (hr : r≤n) : rank (pins x a (k+r))+r≤n := by
    induction r with
    | zero => exact start
    | succ r ih =>
      have dec := (h.progress (k+r)).2 ((eq _ (by omega) (by omega)).trans
        (eq _ (by omega) (by omega)).symm)
      have prev := ih (by omega)
      rw [←Nat.add_assoc k r 1]
      omega
  have hi := desc n (by omega)
  have pos := (h.bound (k+n)).1
  omega

theorem Core.both (h : Core x a) (k : Nat) :
    (∃ j, k≤j ∧ j≤k+2 ∧ signal x a j=false) ∧
    (∃ j, k≤j ∧ j≤k+6 ∧ signal x a j=true) := ⟨h.pulse k false,h.pulse k true⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
