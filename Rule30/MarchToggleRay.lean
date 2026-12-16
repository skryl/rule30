import Rule30.MarchToggle

namespace Rule30.MovingReel.March.Toggle
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! Two ordinary ticks place a at the high bit of the next
13-cell instruction. The other twelve bits are constant. -/

open Watched.Control (Rail build)
open Watched.Control.Motion.Vault.Ray (wire walk readout across)
def head (p : Row) (d : Bool) := route (orders d) p
def pad (p : Row) : Rail := fun k=>head p false (-10-k)
def load (p : Row) : Row := fun j=>wire (relay false false) 2 (pad p) (-1-j).toNat
def model (p : Row) (x : Nat) := view (build (wire x 2 (pad p)) x) 1
def sense (z : Row) := view (run z 2) 11
def result (p : Row) (x : Nat) := view (build (pad p) (walk x 2)) 10

theorem sameHead (p : Row) (d : Bool) (j : Int) (l : j< -1) :
    head p d j=head p false j := by
  let r := route (List.replicate 4 keep) p
  have e (i : Nat) : Echo.pair (cmd d) r i=Echo.pair (cmd false) r i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Echo.back,Echo.back,ih]
  change Echo.field (cmd d) r j=Echo.field (cmd false) r j
  rw [Echo.field,Echo.field]
  split
  · have h : ∀k : Fin 12,(cmd d).arm.testBit k.val=(cmd false).arm.testBit k.val := by
      cases d <;> decide +kernel
    exact h ⟨(j+13).toNat,by omega⟩
  rw [e]

theorem alignment (a b : Bool) (p : Row) :
    wire (relay false false) 2 (pad p)=wire (relay a b) 2 (pad p) := by
  apply Watched.Control.Motion.Vault.Ray.common
  have h : ∀u : Fin 2,readout (relay false false) u.val=readout (relay a b) u.val := by
    cases a <;> cases b <;> decide +kernel
  exact fun u e=>h ⟨u,e⟩

theorem advance (w : Echo.West z (load p)) (h : Has z (record a b)) :
    ∀j<20,sense z j=result p (relay a b) j := by
  have pre (j : Int) (l : j<33) : z j=model p (relay a b) j := by
    by_cases d : j<0
    · rw [w _ d,load,model,view,build,if_pos (by omega),alignment a b,
        show (-(1+j)).toNat=(-1-j).toNat by omega]
    rw [model,view,build,if_neg (by omega),show (1+j-1).toNat=j.toNat by omega,
      ←show word z 0 33=relay a b from h,
      Center.word_bit _ _ (by omega),show (0:Int)+↑j.toNat=j by omega]
  intro j l
  rw [sense,view,light_cone (y:=model p (relay a b)) (fun i _ g=>pre i (by omega)),
    model,view_run,view,result,view,←across,Diagonal.Packets.Ground.right,
    show (1:Int)+(11+j)=10+j+↑(2:Nat) by omega]

theorem suffix (a b : Bool) (j : Int) (l : -9≤j) (g : j<0) :
    (walk (relay a b) 2).testBit (10+j-1).toNat=(cmd a).arm.testBit (j+13).toNat := by
  have y : ∀u : Fin 9,(walk (relay a b) 2).testBit u.val=(cmd a).arm.testBit (u.val+4) := by
    cases a <;> cases b <;> decide +kernel
  rw [show (j+13).toNat=(10+j-1).toNat+4 by omega]
  exact y ⟨(10+j-1).toNat,by omega⟩

theorem decoding (w : Echo.West z (load p)) (h : Has z (record a b)) :
    sense z (-1)=a ∧ Echo.West (sense z) (head p a) ∧ Has (sense z) (payload a b) := by
  have r := advance w h
  have f : Echo.West (sense z) (head p a) := by
    intro j l
    rw [r _ (by omega),result,view,build]
    split
    · rw [pad,show (-10:Int)-↑(-(10+j)).toNat=j by omega,sameHead p a j (by omega)]
    change _=Echo.field (cmd a) (route (List.replicate 4 keep) p) j
    rw [Echo.field,if_pos (by omega)]
    exact suffix a b j (by omega) l
  refine ⟨(f (-1) (by decide)).trans ?_,f,?_⟩
  · cases a <;> rfl
  change word (sense z) 0 20=cargo a b
  rw [Center.words_equal (y:=result (fun _=>false) (relay a b)) (b:=0)
    (fun i d=>by rw [r _ (by omega),result,result,view,view,build,build,
      if_neg (by omega),if_neg (by omega)])]
  cases a <;> cases b <;> decide +kernel

end Rule30.MovingReel.March.Toggle
