import Rule30.CopperGuardHarborBayShield

/-! The first clear erases the supplied bit at the register,
yet its effect on the eastern cells returns as new commands.
All six possible 34-bit starts of the raised register agree
on the entire seven-instruction trace. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

def raised (x : Row) : Row := fun i => if i=10 then true else x i
def starts := [1,2,3,5,6,7].map (fun d : Nat => 0x635fb373+2^31*d)

def stream : Nat → Nat
  | 0 => 492
  | 1 => 251
  | 2 => 39
  | 3 => 328
  | 4 => 369
  | 5 => 69
  | _ => 362

def front19 (k : Nat) := live (decide (k=0)) + 1024*stream k

set_option maxRecDepth 64000 in
set_option maxHeartbeats 50000000 in
private theorem computed :
    ∀k : Fin 7,(choices starts (10*k.val)).all (fun r => r%2^19==front19 k.val)=true := by
  decide +kernel

theorem decoded (h : Boot x) (m : word x 1 34 ∈ starts) (l : k<7) :
    word (sample x k) 1 10=live (decide (k=0)) ∧ operand (sample x k)=stream k := by
  have e : word (sample x k) 1 19=front19 k :=
    allWords (t:=10*k) h m (by unfold width;omega) (computed ⟨k,l⟩)
  rw [show 19=10+9 by decide,join,front19] at e
  change word (sample x k) 1 10+1024*operand (sample x k)=_ at e
  have y : live (decide (k=0))<1024 := by unfold live;cases decide (k=0) <;> decide
  have v := short (sample x k) 1 10
  omega

theorem execute (h : Boot x) (m : word x 1 34 ∈ starts) (l : k<7) :
    Ready (sample x k) ∧ sample x k 10=decide (k=0) ∧
    operand (sample x k)=stream k ∧
    result x k=(if k=6 then none else some false) := by
  obtain ⟨p,r⟩ := decoded h m l
  have q := register.mp p
  refine ⟨⟨(h.every k).1,q.1⟩,q.2,r,?_⟩
  rw [result,q.2,r]
  exact (show ∀j : Fin 7,command (stream j.val) (decide (j.val=0))=
    (if j.val=6 then none else some false) by decide +kernel) ⟨k,l⟩

theorem fired (h : Boot x) (m : word x 1 34 ∈ starts) :
    Stops x 6 ∧ FirstPair x 1 86 := by
  have f : Stops x 6 := by
    constructor
    · intro j l
      rw [(execute h m (show j<7 by omega)).2.2.2,if_neg (by omega)]
      exact fun r => Option.noConfusion r
    simpa only [if_pos rfl] using (execute h m (show 6<7 by decide)).2.2.2
  have a := (execute h m (show 0<7 by decide)).1
  change Ready x at a
  have z := Stops.first f a
  rw [show 10*6+26=86 by decide] at z
  exact ⟨f,z⟩

end Bay

end Rule30.Copper.GuardHarbor
