import Rule30.QuickStopWall
import Rule30.QuickStopBreak

/-! A finite bit string is installed one bit per pair of cycles.
The isolated eastern one records a size class and never enters
the protected computation. -/
namespace Rule30.Quick.Stop

abbrev Tape := List Bool

def bit (w : Tape) (i : Nat) := (w[i]?).getD false

theorem bit_iff (w : Tape) (i : Nat) : bit w i=true ↔ w[i]?=some true := by
  unfold bit
  cases w[i]? with
  | none => decide
  | some b => cases b <;> decide

def pulse (w : Tape) : Stream := fun k => decide (k%2=1) && bit w (k/2)

theorem spaced (w : Tape) : Spaced (pulse w) := by
  intro k h
  have e := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  simp [pulse,show (k+1)%2=0 by omega]

theorem slot (w : Tape) (k : Nat) : pulse w (2*k+1)=bit w k := by
  simp [pulse,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]

theorem quiet_end (w : Tape) (k : Nat) (l : 2*w.length≤k) : pulse w k=false := by
  simp [pulse,bit,List.getElem?_eq_none (by omega : w.length≤k/2)]

structure Plan where
  depth : Nat
  bits : Tape

namespace Plan

def width (p : Plan) := 5+286*p.bits.length

def anchor (p : Plan) : Int := 1-↑p.width

def stop (p : Plan) := 35+3*2^p.depth

def board (p : Plan) : Row := fun i =>
  if i≤35 then initial (pulse p.bits) i else decide (i=↑p.stop)

theorem active (p : Plan) : Installed (pulse p.bits) p.board := by
  constructor
  · intro j
    rw [board,if_pos (by omega),initial,Decade.west]
  apply entrance
  rw [show seed=seed%2^35 by decide]
  apply Twenty.equal_mod
  intro i l
  rw [low_bit _ (by omega),board,if_pos (by omega),initial,Decade.east]

theorem western (p : Plan) (j : Nat) : p.board (-↑(j+p.width))=background j := by
  rw [p.active.1,width,show 5+286*p.bits.length=5+143*(2*p.bits.length) by omega]
  exact bounded (2*p.bits.length) 0 (fun k e => quiet_end _ k (by omega)) j

theorem eastern (p : Plan) (i : Int) (h : 35<i) : p.board i=decide (i=↑p.stop) := by
  rw [board,if_neg (by omega)]

theorem contact (p : Plan) (k : Nat) :
    run p.board (22*k+14) 0=bit p.bits k := by
  rw [show 22*k+14=11*(2*k+1)+3 by omega,p.active.operand,slot]

def code (f : Tape → Plan) : Encoding where
  left := ⟨List.ofFn fun i : Fin 143 => background i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start w := (f w).anchor
  data w := List.ofFn fun i : Fin ((f w).width+(f w).stop) =>
    (f w).board ((f w).anchor+↑i.val)

theorem encoded (f : Tape → Plan) (w : Tape) : (code f).row w=(f w).board := by
  let p := f w
  funext i
  rw [Encoding.row]
  by_cases lo : i<p.anchor
  · rw [if_pos (show i<(code f).start w from lo)]
    let j := (p.anchor-i-1).toNat
    have h : (code f).left.read ((code f).start w-i-1).toNat=background j := by
      simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+p.width) by unfold j;unfold anchor at *;omega]
    exact (western p j).symm
  rw [if_neg (show ¬i<(code f).start w from lo)]
  have l : ((code f).data w).length=p.width+p.stop := by simp only [code,List.length_ofFn];rfl
  have s : (code f).start w=p.anchor := rfl
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (f w).anchor+↑(i-(f w).anchor).toNat=i by change ¬i<(f w).anchor at lo;omega]
  next h =>
    rw [l,s] at h
    have e : (p.stop:Int)<i := by unfold anchor at lo h;omega
    have q : 35≤p.stop := by unfold stop;omega
    change (code f).right.read _=p.board i
    rw [eastern _ _ (by omega),decide_eq_false (by omega)]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

end Plan
end Rule30.Quick.Stop
