import Rule30.HiddenTileTwigGuard

/-! The output consists of a restored packet and the unchanged
remaining rack. The latter includes all future control sites. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair)
open Fir (view)
open Restart (under)
open Two.Feedback
open Two.Feedback.Control
open Two.Feedback.Five (Held)
open Routing.Op (LeftEq)
open Recurrent (frame)
open Reed (history)
open Mast (row)

variable {v w : Nat → Row} {i : Slot} {x y : Row} {d j t : Nat} {r : Bool}

theorem target.top (y : Row) : Strip (target y) 0 9 190 := by
  have s := commands.safe
  rw [commands,List.all_cons,Bool.and_eq_true] at s
  have h := (Routing.Op.ready (Dense.shielded s.1) (Dense.load [496229] y)).1
  intro j l
  have a := h (10+j) (by change 10+j<19;omega)
  change (195167:Nat).testBit (10+j)=Dense.load commands y (-19+↑(10+j:Nat)) at a
  rw [target,view,show (-9:Int)+(0+↑j)= -19+↑(10+j:Nat) by omega,←a]
  exact (by decide : ∀k : Fin 9,(195167:Nat).testBit (10+k.val)=(190:Nat).testBit k.val)
    ⟨j,l⟩

theorem Follow.packet (f : Follow v w y) (g : Result w i) :
    Held (frame (view (v 7376) 9) 2) y (last i) := by
  obtain ⟨k,a,c⟩ := g.release
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at c
  have l (m : Nat) (b : m<31) : v 7376 m=(k-1).testBit m := by
    rw [f.agree _ _ (by omega) (by omega),a.2 31 m b]
  have e : LeftEq (view (v 7376) 9) (Dense.load commands y) := by
    intro j h
    rw [view]
    change v 7376 (9+j)=_
    have s : target y (9+j)=Dense.load commands y j := by
      rw [target,view,show (-9:Int)+(9+j)=j by omega]
    rw [←s]
    by_cases b : 9+j<0
    · exact f.enter g _ b
    let m := (9+j).toNat
    have z : (9:Int)+j=↑m := by unfold m;omega
    rw [z,l m (by omega),←Int.zero_add (↑m:Int),target.top y m (by omega),←c.1.2,
      show 512=2^9 by decide,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and]
  have h : Packet.Has (view (v 7376) 9) 0 22 (((k-1)>>>9)%2^22) := by
    intro m a
    rw [view,show (9:Int)+(0+↑m)=↑(9+m:Nat) by omega,l (9+m) (by omega),
      Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and,Nat.testBit_shiftRight]
  exact Five.run_all commands.safe e h c.2

theorem Ready.agree (g : Ready x i y) (t : Nat) (j : Int)
    (l : -7376+↑t≤j) (u : j+↑t<7410) :
    run x t j=run (row (seed i)) t j := by
  apply light_cone
  intro k a b
  rw [g _ (by omega),source,if_neg (by omega)]

theorem Ready.normal (g : Ready x i y) :
    Follow (run x) (run (row (seed i))) y := by
  refine ⟨?_,g.agree,fun _ _ _ _ => rfl⟩
  intro j l
  rw [run,g _ (by omega),source,if_pos l]

theorem Ready.edits (g : Ready x i y) (d j : Nat) :
    Follow (history x d j) (history (row (seed i)) d j) y := by
  refine ⟨?_,?_,fun t _ k a => Birch.editStep _ _ _ _ _ a⟩
  · intro k a
    rw [history]
    split
    · exact g.normal.lower k a
    rw [show d=0 by omega,Nat.sub_self,run,Mast.altered,run,Mast.flip,if_neg (by omega),
      g _ (by omega),source,if_pos a]
  intro t k a b
  apply Birch.editCone
  intro u l h
  rw [g _ (by omega),source,if_neg (by omega)]

theorem Ready.output (g : Ready x i y) :
    Held (view (run x 7402) (-3)) y (last i) := by
  have h : frame (view (run x 7376) 9) 2=view (run x 7402) (-3) := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view];congr 1;omega
  rw [←h]
  exact g.normal.packet (present i)

theorem Ready.veto (g : Ready x (Willow.pair true r) y) (a : Strike d j) :
    Held (view (history x d j 7402) (-3)) y (last (Willow.pair false r)) := by
  have l : d≤7376 := by rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h : frame (view (history x d j 7376) 9) 2=view (history x d j 7402) (-3) := by
    funext k
    rw [frame,Fir.view_run,←Birch.editResume _ _ _ _ _ l,view,view];congr 1;omega
  rw [←h]
  exact (g.edits d j).packet (changed a)

end Rule30.HiddenTile.Twig
