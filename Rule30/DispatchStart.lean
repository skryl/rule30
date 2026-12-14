import Rule30.DispatchGate
import Rule30.PairComputer

/-!
Start with a single freely chosen address bit at site 177. The two
launch columns prior to the first read are independent of that bit.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch
open Ruler
open Pulse (address place address_place place_address)

def pad (s : Bool) := Launch.prepared loop true s

def boot (p : Plan) : Nat → Nat → Bool
  | 0 => fun t => frame (pad false) t (-2456)
  | 1 => fun t => frame (pad false) t (-2457)
  | d+2 => makeColumn 687 (material p 0 d) (boot p (d+1)) (boot p d)

def seed (p : Plan) (s : Bool) : Row := fun j =>
  if j< -2457 then boot p (address j+2) 0 else pad s j

def computer (p : Plan) (s : Bool) := shift (seed p s) (-1769)

variable {p : Plan} {s : Bool} {j : Int}

theorem support (p : Plan) (s : Bool) (j : Int) (hi : 763≤j) : computer p s j=false := by
  rw [computer,shift,seed,if_neg (by omega)]
  exact Launch.blank _ _ _ _ hi

theorem input (p : Plan) (s : Bool) : computer p s 177=s := by
  rw [computer,shift,seed,if_neg (by decide)]
  exact (Launch.inputs _ _ _).2

theorem same (p : Plan) (s r : Bool) (j : Int) (ne : j≠177) :
    computer p s j=computer p r j := by
  by_cases x : j=175
  · subst j
    rw [computer,computer,shift,shift,seed,seed,if_neg (by decide),if_neg (by decide)]
    exact (Launch.inputs _ _ _).1.trans (Launch.inputs _ _ _).1.symm
  rw [computer,computer,shift,shift,seed,seed]
  split
  · rfl
  exact Launch.independent loop true s true r j x ne

private theorem far (p : Plan) (s : Bool) (t : Nat) (j : Int) (lo : -2457≤j) :
    frame (seed p s) t j=frame (pad s) t j := by
  apply light_cone
  intro k a _
  rw [seed,if_neg (by omega)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem table (s : Bool) :
    safe 2 (Launch.wire true s) (Launch.wire true false) 687=true := by
  cases s <;> decide +kernel

private theorem barrier (p : Plan) (s : Bool) {t : Nat} (lt : t<687)
    (k : Nat) (small : k<2) :
    frame (seed p s) t (-2456-k)=boot p k t := by
  rw [far _ _ _ _ (by omega)]
  have v := (earlier (table s) t lt).read (1-k) (by omega)
  rw [← (Launch.packed loop true s).after _ _,← (Launch.packed loop true false).after _ _,
      show (-2457:Int)+↑(1-k:Nat)= -2456-k by omega] at v
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> exact v

private theorem transmit (p : Plan) (s : Bool) {t : Nat} (le : t≤687) (d : Nat) :
    frame (seed p s) t (-2458-d)=boot p (d+2) t := by
  induction t generalizing d with
  | zero =>
    rw [origin,seed,if_pos (by omega),show address (-2458-d)=d by unfold address;omega]
  | succ t ih =>
    have old (j : Nat) : frame (seed p s) t (-2456-j)=boot p j t := by
      by_cases h : j<2
      · exact barrier _ _ (by omega) _ h
      have u := ih (by omega) (j-2)
      rw [show (-2458:Int)-↑(j-2:Nat)= -2456-j by omega,Nat.sub_add_cancel (by omega)] at u
      exact u
    rw [add,tick,boot,makeColumn.step _ _ _ _ (by omega),ih (by omega),
        show (-2458:Int)-d+1= -2456-↑(d+1:Nat) by omega,
        show (-2458:Int)-d+2= -2456-d by omega,old,old]
    rfl

theorem start (p : Plan) (s : Bool) : Active p 0 (true,s) (frame (seed p s) 687) := by
  obtain ⟨⟨a,i,l,z⟩,_⟩ := Launch.activate loop true s
  refine ⟨⟨fun k hk => ?_,i,l,fun k hk => ?_⟩,fun j lo => ?_⟩
  · exact (far _ _ _ _ (by omega)).trans (a k hk)
  · exact (far _ _ _ _ (by omega)).trans (z k hk)
  rw [show j= -2458-↑(address j) by unfold address;omega,transmit _ _ (by decide),
      boot,makeColumn.end_at,show address (-2458-↑(address j))=address j by unfold address;omega]

end Rule30.Rotor.Front.Pair.Dispatch
