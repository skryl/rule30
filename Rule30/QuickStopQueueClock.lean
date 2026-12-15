import Rule30.QuickStopFreeCode
import Rule30.CompassQueueFlareRunwayClock

/-! The same fixed western half-line supplies all dyadic
mismatch bounds of a moving Queue clock. A finite input sets
the cap and a separate upper strip carrying the Queue data. -/
namespace Rule30.Quick.Stop.Free.Port.Queue
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare (Base inspect)
open Flare.Retry.Anchor.Runway (Tape tape take short bits)
open Fast (Clock Top)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk)
open Rotor.Front.Pair.Compass.Pulse (Word)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem westCheck : ∀ i : Fin 143,
    background i.val=Flare.bit (42-↑i.val) := by
  decide +kernel

theorem west {x : Row} (a : Primed x) : Base x (-143) 47 := by
  intro i h
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑(j+5:Nat) := ⟨(-i-5).toNat,by omega⟩
  rw [a.1]
  change background j=_
  rw [←read_mod,westCheck ⟨j%143,by omega⟩]
  apply Flare.same
  dsimp only;omega

def mount {x : Row} {z : Nat} {r : Int} (a : Primed x) (b : Top x r z)
    (h : 0≤r) (k u e : Nat) (g : walk z (2^u)>>>k=z>>>k) : Clock where
  x := x
  d := r+↑k
  P := 2^u
  E := e
  H := b.returns g
  B j := (r+↑k-inspect (-143) (2^(u+j))).toNat
  L j := by
    have y := Flare.interior (-143) (2^(u+j))
    rw [←Nat.pow_add,
      show r+↑k-↑(r+↑k-inspect (-143) (2^(u+j))).toNat=inspect (-143) (2^(u+j)) by omega]
    exact (west a).changed _

def program : CTS.Program where
  size := 3
  positive := by decide
  rules i := if i.val=0 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true] else []).length≤2
    split <;> decide

def strip := 0x6a4b24a1a5a8e
def load (s : Tape) := strip ||| (bits s <<< 53)
def start (s : Tape) := seedRow (load s)
def code : Encoding where
  left := Port.code.left
  right := Port.code.right
  start _ := -4
  data w := List.ofFn fun i : Fin 95 => start (take w) (-4+↑i.val)

variable (s : Tape)

theorem size : load s<2^90 := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

theorem ready : Primed (start s) := by
  apply init
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

theorem encoded (w : Word) : code.row w=start (take w) := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -4
  · rw [if_pos (show i<code.start w from lo)]
    let j := (-4-i-1).toNat
    have h : code.left.read (code.start w-i-1).toNat=background j := by
      simp only [code,Port.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+5:Nat) by unfold j;omega,(ready _).1]
    rfl
  rw [if_neg (show ¬i<code.start w from lo)]
  have l : (code.data w).length=95 := by rw [code,List.length_ofFn]
  have r : code.start w= -4 := rfl
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -4+↑(i-(-4)).toNat=i by omega]
  next h =>
    rw [l,r] at h
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [start,seedRow,Decade.east,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (size _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (show ∀ j,(⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem upper : Top (start s) 54 (bits s) := by
  intro i
  rw [show (54:Int)+↑i=1+↑(53+i:Nat) by omega,start,seedRow,Decade.east,load,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : strip<2^53)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

def clock := mount (ready s) (upper s) (by decide) 35 1 (Rotor.Front.Pair.Compass.Queue.launch 0 (tape s))
  (Flare.Retry.Anchor.Runway.returns s)

theorem loaded : (clock s).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (walk (bits s) 1).testBit (36+i.val))=Fast.raw program := by
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(upper s).run 1 (36+i.val)]
  change frame (start s) 1 (89+1+↑i.val)=_
  exact congrArg (frame (start s) 1)
    (show (89:Int)+1+↑i.val=54+↑(36+i.val:Nat) by omega)

theorem raw (i : Nat) : (clock s).RawReport [1,0,0] 1 i 0 ↔
    target.marked (Flare.Focus.Path.state program (tape s) i) :=
  ((clock s).rawMarkedStep (p:=target) (loaded s) ((clock s).start (w:=tape s) rfl) i).symm

end Rule30.Quick.Stop.Free.Port.Queue
