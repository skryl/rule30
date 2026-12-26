import Rule30.SuccinctWest
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicInput
import Rule30.Locality

/-! Access and isolation for compressed operands. A finite replay of r
selectors only needs the first 21r cells of the eastern input. The
unseen suffix can still be recovered from the growing register. -/
namespace Rule30.Succinct
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open WestEight.Command
set_option Elab.async false
set_option maxHeartbeats 2400000

namespace Word

def clipped (w : Word) (n : Nat) : Word :=
  lit (List.ofFn (fun i : Fin n => w.bit i.val))

theorem prefix_bit (w : Word) {i n : Nat} (h : i<n) :
    (w.clipped n).bit i=w.bit i := by
  simp [clipped,bit,lookup,List.getElem?_ofFn,h]

theorem prefix_run (w : Word) (n : Nat) (f : Nat → Bool) (t : Nat) (p : Int)
    (h : p+↑t<↑n) :
    run (between f (w.clipped n)) t p=run (between f w) t p := by
  apply light_cone
  intro j _ u
  simp only [between]
  split
  · rfl
  exact w.prefix_bit (by omega)

theorem marked_cost (w : Word) : w.marked.code.length=w.code.length+8 := by
  rw [marked,code,List.length_cons,List.length_cons,List.length_append]
  simp only [code,List.length_cons,List.length_append,List.length_nil,number_length,
    show Nat.log2 1=0 from Nat.log2_two_pow (n:=0)]

end Word

namespace West.Mux

def row := system (Loop.ring Logic.code) 0

def operand (a b c : Bool) (w : Word) : Word :=
  .join (.lit (List.ofFn (fun i : Fin 21 => (Logic.patch a b c).testBit i.val))) w

theorem operand_size (a b c : Bool) (w : Word) :
    (operand a b c w).width=21+w.width ∧
    (operand a b c w).code.length=w.code.length+36 := by
  have x : 4≤Nat.log2 21 := (Nat.le_log2 (by decide)).2 (by decide)
  have y : Nat.log2 21<5 := (Nat.log2_lt (by decide)).2 (by decide)
  simp only [operand,Word.width,Word.code,List.length_cons,List.length_append,
    List.length_ofFn,number_length,show Nat.log2 21=4 by omega]
  exact ⟨trivial,by omega⟩

theorem packed (a b c : Bool) (w : Word) :
    (operand a b c w).packed=Logic.input a b c w.packed := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Word.packed_bit,Logic.input]
  by_cases l : i<21
  · rw [Logic.fixPrefix _ _ _ _ l]
    simp only [operand,Word.bit,Word.lookup,Word.width,List.length_ofFn,if_pos l,
      List.getElem?_ofFn,dif_pos l,Option.getD_some]
  rw [Logic.suffix _ _ _ _ (by omega),Word.packed_bit]
  simp [operand,Word.bit,Word.lookup,Word.width,l]

theorem install (w : Word) : row w=Loop.row Logic.code w.packed :=
  boot (Loop.ring Logic.code) 0 w

theorem first (a b c : Bool) (w : Word) :
    let x := row (operand a b c w)
    run x 16 (-2)=a ∧ run x 16 2=b ∧ run x 16 4=c ∧
    run x 24 (-3)=Logic.choose a b c := by
  rw [install,packed]
  exact Logic.visible a b c w.packed

def gate (x : Row) (k : Nat) : Prop :=
  let t := 24*k+16
  let p : Int := -3*↑k-2
  run x (t+8) (p-1)=if run x t (p+6) then run x t (p+4) else !run x t p

theorem all (w : Word) (k : Nat) : gate (row w) k := by
  rw [install]
  exact Logic.multiplexer w.packed k

/-- The ordinary light cone of the output includes one more bit.
The physical selector equation eliminates this endpoint. -/
theorem replay (w : Word) (r k : Nat) (h : k<r) :
    let x := row (w.clipped (21*r))
    let y := row w
    let t := 24*k+16
    let p : Int := -3*↑k-2
    (∀j : Nat,j≤6 → run x t (p+↑j)=run y t (p+↑j)) ∧
    run x (t+8) (p-1)=run y (t+8) (p-1) := by
  have g (j : Nat) (l : j≤6) :
      run (row (w.clipped (21*r))) (24*k+16) (-3*↑k-2+↑j)=
      run (row w) (24*k+16) (-3*↑k-2+↑j) :=
    w.prefix_run (21*r) _ _ _ (by omega)
  refine ⟨g,?_⟩
  have m := all (w.clipped (21*r)) k
  have n := all w k
  unfold gate at m n
  dsimp only at m n ⊢
  rw [m,n,show run (row (w.clipped (21*r))) (24*k+16) (-3*↑k-2+6)=_ from g 6 (by decide),
    show run (row (w.clipped (21*r))) (24*k+16) (-3*↑k-2+4)=_ from g 4 (by decide)]
  have e := g 0 (by decide)
  simp only [Int.ofNat_zero,Int.add_zero] at e
  rw [e]
  rfl

theorem fixed :
    ∃m : Loader, (∀w : Word,m.explicit.row w.code=row w) ∧
    (∀w : Word,∀k,gate (m.explicit.row w.code) k) ∧
    (∀u v : Word,∀t : Nat,
      (∀i : Nat,run (m.explicit.row u.marked.code) (8*t) (0-↑t+↑i)=
       run (m.explicit.row v.marked.code) (8*t) (0-↑t+↑i)) → u.expand=v.expand) := by
  obtain ⟨b,_,hb⟩ := common (Loop.ring Logic.code) 0
  refine ⟨b.machine,hb,?_,?_⟩
  · intro w k
    rw [hb]
    exact all w k
  intro u v t h
  simp only [hb] at h
  exact retained (Loop.ring Logic.code) 0 t h

end West.Mux
end Rule30.Succinct
