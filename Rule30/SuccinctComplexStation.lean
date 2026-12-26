import Rule30.SuccinctComplexReport

/-!
For every pair of equal input widths, identify every site of the
two-sheet starting row with the fixed sixteen-site first-report board.
The upper bound on the first report is proved on that same board.
-/
namespace Rule30.Succinct.Complex.Report
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Rotor
open Complexity.Packed.Binary.Patch.Race (Decides)
set_option maxHeartbeats 3300000
set_option maxRecDepth 5200
set_option Elab.async false
attribute [local irreducible] Rule30.run Program.board

def cells (v : List Bool) := Sheet.tape v ++ (ending v.length).expand

theorem wide (v : List Bool) : (cells v).length=Program.size v.length+1 := by
  rw [cells,List.length_append,Sheet.tapeSize,Word.length]
  exact span _

theorem entry (v : List Bool) (j : Nat) (h : j<(cells v).length) :
    (cells v)[j]?=some (Bell.row v true (↑(Program.anchor v.length)-↑j)) := by
  have f : (Sheet.tape v).length=Bell.start v.length := Sheet.tapeSize v
  have k := span v.length
  have l := size v.length
  rw [wide] at h
  rw [cells,Bell.row,Bell.edge]
  by_cases e : j<Bell.start v.length
  · rw [List.getElem?_append_left (by omega),Sheet.atTape _ _ (by omega),if_neg (by omega),
      Program.copied _ _ (by unfold Bell.start at e;omega),
      show (↑(Program.anchor v.length):Int)-↑j-↑(Program.anchor v.length)= -↑j by omega]
  rw [List.getElem?_append_right (by omega),f,printed _ _ (by omega)]
  by_cases z : j=Program.size v.length
  · rw [if_pos (by omega),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (by omega),Bell.read v j (by omega) (by omega)]

theorem fixed (v : List Bool) :
    (Seed.mk (Bell.edge v.length) (.lit (cells v).reverse)).row blank blank=Bell.row v true := by
  funext p
  simp only [Seed.row,Word.width,List.length_reverse,wide,blank_read,Bell.edge]
  split
  · rw [Bell.row,Bell.edge,if_neg (by omega),Program.blank _ _ (by omega)]
  split
  · rw [Word.bit,Word.lookup,List.getElem?_reverse (by rw [wide];omega),wide,
      show Program.size v.length+1-1-
        (p-(↑(Program.anchor v.length)-↑(Program.size v.length))).toNat=
          (↑(Program.anchor v.length)-p).toNat by omega,
      entry _ _ (by rw [wide];omega),
      show (↑(Program.anchor v.length):Int)-↑(↑(Program.anchor v.length)-p).toNat=p by omega]
    rfl
  rw [Bell.row,Bell.edge,if_neg (by omega),Program.blank _ _ (by omega)]

def machine : Loader where
  left := blank
  right := blank
  compile xs :=
    match Word.parse xs.length xs with
    | some (u,z) =>
      match Word.decode z with
      | some v => seed u v
      | none => ⟨0,.lit []⟩
    | none => ⟨0,.lit []⟩

def binary (u v : Word) := Sheet.code (data u) (mask v)

theorem loaded (x y : Word) :
    machine.explicit.row (Sheet.code x y)=(seed x y).row blank blank := by
  rw [←Loader.equal,Loader.install]
  simp only [machine,Sheet.code,Word.parse_ok x y.code (x.code++y.code).length (by simp),
    Word.roundtrip]

theorem board (u v : Word) (h : u.width=v.width) :
    machine.explicit.row (binary u v)=Bell.row (commands (u.expand.zip v.expand)) true := by
  have a : (commands (u.expand.zip v.expand)).length=10*u.width := by
    rw [total,List.length_zip,Word.length,Word.length,←h,Nat.min_self]
  rw [binary,loaded,←fixed,seed,together _ _ h,port,(bounds u).1,cells,a,Bell.edge,h,
    show (↑(Program.anchor (10*v.width)):Int)+1-↑(Program.size (10*v.width)+1:Nat)=
      ↑(Program.anchor (10*v.width))-↑(Program.size (10*v.width)) by omega]

theorem first (u v : Word) (h : u.width=v.width) (b : Bool) (t : Nat) :
    Bell.First (machine.explicit.row (binary u v)) b t ↔
      t=Program.clock (commands (u.expand.zip v.expand)) ∧
      b=Program.bit (commands (u.expand.zip v.expand)) := by
  rw [board _ _ h,Bell.exactFirst,Bool.true_and]

theorem result (u v : Word) (h : u.width=v.width) {w : List Complexity.Balanced.Op} {b : Bool}
    (a : Sheet.stream u v=letters w) (g : Complexity.Packed.Holds w b) :
    Decides (machine.explicit.row (binary u v)) b := by
  let x := commands (u.expand.zip v.expand)
  have e : Program.bit x=(!b) := by
    rw [Program.bit,show x=commands (u.expand.zip v.expand) from rfl,
      label (v:=u.expand.zip v.expand) a g]
    cases b <;> decide
  rw [board _ _ h]
  change Decides (Bell.row x true) b
  rw [Decides,Bell.win,e]
  refine ⟨by cases b <;> decide,Program.clock x,?_,?_⟩
  · rw [Bell.exactFirst,e,Bool.true_and]
    exact ⟨rfl,rfl⟩
  rw [Bell.response,e,Bool.true_and,Bool.not_not]

end Rule30.Succinct.Complex.Report
