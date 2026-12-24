import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandInsert

/-!
The encoded west evolves to the next complete profile independently of arbitrary eastern data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {p : Nat → Bool} {w : Nat}

theorem extended (h : Edge x o (pull w p)) (k : Nat) :
    Rule30.run x 8 (o-1-1-↑(k+8 : Nat))=p (k+8) := by
  have a (i : Nat) (l : i<17) :
      (trail w p (k+1)).testBit i=x (o-18-↑k+↑i) := by
    rw [trailBit _ _ _ _ (by omega),show o-18-↑k+↑i=o-1-↑(k+1+16-i : Nat) by omega,h]
  have q := clock _ _ _ _ a 8 0 (by decide)
  rw [show o-18-↑k+↑(0:Nat)+↑(8:Nat)=o-1-1-↑(k+8:Nat) by omega,
    trail,computed] at q
  exact q.symm

theorem headPart (h : Edge x o (pull w p)) (i : Nat) (l : i<24) :
    (join 1 17 w (word x o 7)).testBit i=x (o-17+↑i) := by
  by_cases a : i<17
  · have q := join_left (L:=1) (j:=0) (x:=w) (y:=word x o 7) (by decide) a
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [q,show o-17+↑i=o-1-↑(16-i:Nat) by omega,h,pull,
      if_pos (by omega),show 16-(16-i)=i by omega]
  have q := join_right (L:=1) (j:=0) (x:=w) (y:=word x o 7) (show 17≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at q
  rw [q,takeWord _ _ _ _ (by omega),show o+↑(i-17:Nat)=o-17+↑i by omega]

theorem link {c : Op} {n : Fin 6} (h : Edge x o (pull (patch c n) p))
    (f : Fits p n) : Edge (Rule30.run x 8) (o-1) p := by
  intro k
  by_cases r : k<8
  · have a := clock _ _ _ _ (headPart h) 8 (7-k) (by omega)
    have z := clearing c.m c.u n ⟨word x o 7,pack_lt _ _⟩
    have e := congrArg (fun u : Nat => u.testBit (7-k)) z
    change (evolve (join 1 17 (patch c n) (word x o 7)) 8%256).testBit (7-k)=_ at e
    rw [show 256=2^8 from rfl,Nat.testBit_mod_two_pow,
      decide_eq_true (show 7-k<8 by omega),Bool.true_and,a,
      show o-17+↑(7-k:Nat)+↑(8:Nat)=o-1-1-↑k by omega] at e
    rw [f k r]
    exact e
  obtain ⟨j,rfl⟩ : ∃j,k=j+8 := ⟨k-8,by omega⟩
  exact extended h j

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
