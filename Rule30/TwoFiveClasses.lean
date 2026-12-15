import Rule30.TwoFiveReceiver

/-!
The information that three adjacent raw bits can leave after two
ticks with a common left tape and arbitrary right continuation.
The response may use the whole second row, hence all later rows.
Each collision below already has right tails of period three.
-/
namespace Rule30.Two.Feedback.Five.Classes
open Packet Routing.Op Plan.Packed

abbrev Triple := Fin 8

def Legal {α : Type} (f : Triple → α) :=
  f 2=f 6 ∧ f 3=f 5 ∧ f 3=f 7 ∧ (f 1=f 3 ∨ f 1=f 2)

def Robust {α : Type} (f : Triple → α) :=
  ∃ l : Row, ∃ observe : Row → α, ∀ (x : Row) (u : Triple),
    LeftEq x l → Has x 0 3 u.val → observe (run x 2)=f u

private def witness (l : Row) (u : Nat) : Row := fun i =>
  if i<0 then l i else if i<3 then u.testBit i.toNat else u.testBit (3+(i%3).toNat)

private def low (w : Nat) : Row := fun i => w.testBit (i+4).toNat

private def view (w u : Nat) (i : Fin 10) := run (witness (low w) u) 2 (i.val-2:Int)

set_option maxHeartbeats 4000000 in
private theorem collisions (w : Fin 16) (i : Fin 10) :
    view w.val 58 i=view w.val 6 i ∧
    view w.val 3 i=view w.val 61 i ∧
    view w.val 59 i=view w.val 7 i ∧
    (if w.val.testBit 3 then view w.val 17 i=view w.val 2 i
      else view w.val 1 i=view w.val 19 i) := by
  decide +revert +kernel

private def key (l : Row) : Fin 16 := ⟨pack (fun i => l (-4+i)) 4,pack_lt _ _⟩

private theorem read (l : Row) (u : Nat) (i : Fin 10) :
    run (witness l u) 2 (i.val-2:Int)=view (key l).val u i := by
  apply light_cone
  intro j lo _
  rw [witness,witness]
  split
  · rw [low,key,pack_bit,decide_eq_true (by omega),Bool.true_and,show -4+↑(j+4).toNat=j by omega]
  rfl

private theorem reduce (l : Row) (u : Nat) (i : Int) (h : 5≤i) :
    run (witness l u) 2 i=run (witness l u) 2 (5+(i-5)%3) := by
  let d := i-(5+(i-5)%3)
  have e : run (witness l u) 2 i=run (fun j => witness l u (j-d)) 2 i := by
    apply light_cone
    intro j lo _
    unfold d
    rw [witness,witness,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 2
    omega
  rw [e,Recurrent.translate,show i-d=5+(i-5)%3 by unfold d;omega]

private theorem same {l : Row} {u v : Nat} (h : ∀ i, view (key l).val u i=view (key l).val v i) :
    run (witness l u) 2=run (witness l v) 2 := by
  funext i
  by_cases e : i< -2
  · apply light_cone
    intro j _ hi
    rw [witness,witness,if_pos (by omega),if_pos (by omega)]
  have eq (j : Int) (lo : -2≤j) (hi : j<8) :
      run (witness l u) 2 j=run (witness l v) 2 j := by
    let k : Fin 10 := ⟨(j+2).toNat,by omega⟩
    have a := (read l u k).trans ((h k).trans (read l v k).symm)
    rwa [show (k.val:Int)-2=j by change (((j+2).toNat:Int)-2=j);omega] at a
  by_cases t : i<8
  · exact eq i (by omega) t
  rw [reduce _ u i (by omega),reduce _ v i (by omega)]
  exact eq _ (by omega) (by omega)

private theorem bits (l : Row) (v : Nat) :
    Has (witness l v) 0 3 ((⟨v%8,by omega⟩ : Triple).val) := by
  intro i hi
  rw [witness,if_neg (by omega),if_pos (by omega),show (0+(i:Int)).toNat=i by omega]
  change (v%2^3).testBit i=_
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem necessary {α : Type} {f : Triple → α} (h : Robust f) : Legal f := by
  obtain ⟨l,o,g⟩ := h
  have force (u v : Nat) (e : ∀ i, view (key l).val u i=view (key l).val v i) :
      f ⟨u%8,by omega⟩=f ⟨v%8,by omega⟩ := by
    rw [← g (witness l u) _ (fun _ hi => if_pos hi) (bits l u),
        ← g (witness l v) _ (fun _ hi => if_pos hi) (bits l v),same e]
  refine ⟨force 58 6 (fun i => (collisions _ i).1),force 3 61 (fun i => (collisions _ i).2.1),
    force 59 7 (fun i => (collisions _ i).2.2.1),?_⟩
  by_cases e : (key l).val.testBit 3=true
  · exact .inr (force 17 2 (fun i => by simpa only [if_pos e] using (collisions (key l) i).2.2.2))
  exact .inl (force 1 19 (fun i => by simpa only [if_neg e] using (collisions (key l) i).2.2.2))

end Rule30.Two.Feedback.Five.Classes
