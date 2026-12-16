import Rule30.MarchMask

namespace Rule30.MovingReel.March.Mask
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d v : Bool} {n i : Nat}
open Toggle (pad model sense result head cmd cargo payload orders sameHead strip operating)

open Watched.Control (Rail build)
open Watched.Control.Motion.Vault.Ray (wire walk readout across)
def load (v : Bool) (p : Row) : Row := fun j=>wire (relay v false false) 2 (pad p) (-1-j).toNat

theorem alignment (v a b : Bool) (p : Row) :
    wire (relay v false false) 2 (pad p)=wire (relay v a b) 2 (pad p) := by
  apply Watched.Control.Motion.Vault.Ray.common
  have h : ∀u : Fin 2,readout (relay v false false) u.val=readout (relay v a b) u.val := by
    cases v <;> cases a <;> cases b <;> decide +kernel
  exact fun u e=>h ⟨u,e⟩

theorem advance (w : Echo.West z (load v p)) (h : Has z (record v a b)) :
    ∀j<20,sense z j=result p (relay v a b) j := by
  have pre (j : Int) (l : j<33) : z j=model p (relay v a b) j := by
    by_cases d : j<0
    · rw [w _ d,load,model,view,build,if_pos (by omega),alignment v a b,
        show (-(1+j)).toNat=(-1-j).toNat by omega]
    rw [model,view,build,if_neg (by omega),show (1+j-1).toNat=j.toNat by omega,
      ←show word z 0 33=relay v a b from h,
      Center.word_bit _ _ (by omega),show (0:Int)+↑j.toNat=j by omega]
  intro j l
  rw [sense,view,light_cone (y:=model p (relay v a b)) (fun i _ g=>pre i (by omega)),
    model,view_run,view,result,view,←across,Diagonal.Packets.Ground.right,
    show (1:Int)+(11+j)=10+j+↑(2:Nat) by omega]

theorem suffix (v a b : Bool) (j : Int) (l : -9≤j) (g : j<0) :
    (walk (relay v a b) 2).testBit (10+j-1).toNat=(cmd (a ^^ v)).arm.testBit (j+13).toNat := by
  have y : ∀u : Fin 9,(walk (relay v a b) 2).testBit u.val=(cmd (a ^^ v)).arm.testBit (u.val+4) := by
    cases v <;> cases a <;> cases b <;> decide +kernel
  rw [show (j+13).toNat=(10+j-1).toNat+4 by omega]
  exact y ⟨(10+j-1).toNat,by omega⟩

theorem decoding (w : Echo.West z (load v p)) (h : Has z (record v a b)) :
    sense z (-1)=(a ^^ v) ∧ Echo.West (sense z) (Toggle.head p (a ^^ v)) ∧ Has (sense z) (payload a b) := by
  have r := advance w h
  have f : Echo.West (sense z) (Toggle.head p (a ^^ v)) := by
    intro j l
    rw [r _ (by omega),result,view,build]
    split
    · rw [pad,show (-10:Int)-↑(-(10+j)).toNat=j by omega,sameHead p (a ^^ v) j (by omega)]
    change _=Echo.field (cmd (a ^^ v)) (route (List.replicate 4 keep) p) j
    rw [Echo.field,if_pos (by omega)]
    exact suffix v a b j (by omega) l
  refine ⟨(f (-1) (by decide)).trans ?_,f,?_⟩
  · cases v <;> cases a <;> rfl
  change word (sense z) 0 20=cargo a b
  rw [Center.words_equal (y:=result (fun _=>false) (relay v a b)) (b:=0)
    (fun i d=>by rw [r _ (by omega),result,result,view,view,build,build,
      if_neg (by omega),if_neg (by omega)])]
  cases v <;> cases a <;> cases b <;> decide +kernel

end Rule30.MovingReel.March.Mask
