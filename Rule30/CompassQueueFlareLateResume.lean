import Rule30.CompassQueueFlareLateSwapCode

/-! Both rows at the intervention tick admit fresh, loaded Queue
clocks. The source table, address and phase are identical. Only the
head and its launch age differ. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
open ForwardLoom
open ForwardLoom.Switch (Tape)
open Fast (Top Clock raw)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
open Prefix (alarm)
open CTS (next initial)

variable (v : Tape) (b : Bool)

def branch := if b then run (q v).x 98 else edit v
def word (b : Bool) := if b then 0x3b5 else 0x3b4

theorem change :
    Copy.flip (branch v true) (coord v 169)=branch v false := rfl

theorem ray : Top (branch v b) (coord v 169) (word b) := by
  have h := (upper v (some true)).run 98
  rw [show Ray.walk (high (some true)) 98=0x3b5 by decide +kernel] at h
  have r : Top (run (board v (some true)) 98) (coord v 169) 0x3b5 := by
    intro i
    have g := h i
    rw [frame,show coord v 71+↑i+↑(98:Nat)=coord v 169+↑i by unfold coord;omega] at g
    exact g
  cases b
  · intro i
    rw [←change,Copy.flip,show branch v true=run (board v (some true)) 98 from rfl,r i,
      show word false=0x3b5 ^^^ 2^0 from rfl,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  exact r

theorem western : Base (branch v b) (left v-220) 47 := by
  intro i hi
  have z : branch v b i=run (board v (some true)) 98 i := by
    cases b
    · rw [←change,Copy.flip,if_neg (by have a := ahead v;unfold coord at *;omega)]
      rfl
    rfl
  rw [z,(plate v (some true)).below _ _ (by omega)]
  apply same
  omega

def resume : Clock where
  x := branch v b
  d := coord v 169+8
  P := 2
  E := launch 3 [b]
  H := (ray v b).returns (k:=8) (by cases b <;> decide +kernel)
  B j := (coord v 169+8-inspect (left v-220) (2^(1+j))).toNat
  L j := by
    have h := interior (left v-220) (2^(1+j))
    have a : left v≤coord v 169 := by have z := ahead v;unfold coord at *;omega
    rw [show 2*2^j=2^(1+j) from (Nat.pow_add 2 1 j).symm,
      show coord v 169+8-↑(coord v 169+8-inspect (left v-220) (2^(1+j))).toNat=
        inspect (left v-220) (2^(1+j)) by omega]
    exact (western v b).changed _

theorem resumeLoaded : (resume v b).Loaded program := by
  have h : (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk (word b) 1).testBit (8+1+i.val))=raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(ray v b).run 1 (8+1+i.val)]
  change frame (branch v b) 1 (coord v 169+8+1+↑i.val)=_
  exact congrArg (frame (branch v b) 1)
    (show coord v 169+8+1+↑i.val=coord v 169+↑(8+1+i.val:Nat) by omega)

theorem pin :
    (resume v b).tap 4=coord v 169 ∧ branch v b (coord v 169)=b := by
  constructor
  · apply (resume v b).locate (ray v b) 4
    change Ray.walk (word b) 32=word b ^^^ 1
    cases b <;> decide +kernel
  have e := ray v b 0
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [e]
  cases b <;> rfl

theorem acted : alarm.eventually (branch v b) ↔
    v.foldl Switch.act (Feed.state b)=.first := by
  cases b
  · exact rerouted v
  change alarm.eventually (run (board v (some true)) 98) ↔ _
  rw [board,during _ (ready _) (by decide : 98≤483)]
  exact entry v (by omega) ((ready (some true)).drop (by decide : 98≤483))

theorem activeHead :
    (resume v b).State (row 1 [b]) 0 ∧
    (resume v b).parse (branch v b) 3 [b]=true := by
  have e : (resume v b).E+0=launch 3 [b] := rfl
  have z := ((resume v b).parsed e ..).mpr ⟨rfl,rfl⟩
  rw [Clock.zero] at z
  exact ⟨⟨3,rfl,e⟩,z⟩

theorem future (i : Nat) :
    (resume v b).RawReport [1,0] 1 i 0 ↔ i=0 ∧ b=true := by
  have h := (resume v b).rawMarkedStep (p:=target) (resumeLoaded v b) (activeHead v b).1 i
  apply h.symm.trans
  cases i with
  | zero =>
    constructor
    · intro a
      exact ⟨rfl,Option.some.inj a.2⟩
    rintro ⟨_,rfl⟩
    exact hit _ _ rfl
  | succ i =>
    rw [iterateSource,nextRow,show picked 1 b=[] by cases b <;> rfl]
    exact iff_of_false (Queue.silent (p:=target) (c:=row 2 []) rfl i) (by simp)

theorem marks :
    (∃ i,(resume [] b).RawReport [1,0] 1 i 0) ↔ alarm.eventually (branch [] b) := by
  rw [acted]
  simp only [future,List.foldl_nil]
  cases b <;> simp [Feed.state]


theorem shared (u : Option Bool) :
    run (board v u) 98 (coord v 169)=true := by
  have e := (upper v u).run 98 0
  rw [frame,show coord v 71+↑(0:Nat)+↑(98:Nat)=coord v 169 by unfold coord;omega] at e
  rw [e]
  cases u with
  | none => decide +kernel
  | some a => cases a <;> decide +kernel

theorem causal :
    Copy.flip (machine.row [false]) 76=machine.row [true] ∧
    Copy.flip (run (machine.row [true]) 98) 169=branch [] false ∧
    (stream [true]).parse (changedRow []) 3 [false]=true ∧
    first (machine.row [true]) 499 ∧
    (∀ t,¬alarm.fires (run (branch [] false) t)) ∧
    (∀ t,¬alarm.fires (run (machine.row [false]) t)) ∧
    ∀ t,¬alarm.fires (run (machine.row []) t) := by
  rw [small _ (by decide : [false].length≤1),small _ (by decide : [true].length≤1),
    small _ (by decide : ([] : List Bool).length≤1)]
  exact ⟨firstChange [],rfl,replacement [],unassisted⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
