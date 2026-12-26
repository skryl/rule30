import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleBoard

/-!
A finite western strip moves into a pair of live inputs. The next
strip is computed with all seven potentially incoming bits free.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4400000

def Strip (x : Row) (o : Int) (m z : Nat) :=
  ∀i : Nat,i<m → x (o-↑m+↑i)=z.testBit i

def Pass (z m w : Nat) :=
  ∀i : Fin 128, (evolve (join 1 (m+9) z i.val) 8)%2^m=w

def Header (z m : Nat) (c : Op) :=
  ∀i : Fin 9,z.testBit (m+i.val)=(token c).testBit i.val

variable {x : Row} {o : Int} {m z w y : Nat} {c : Op}

theorem reduced (h : Strip x o (m+9) z) (f : Pass z m y) :
    Strip (Rule30.run x 8) (o-1) m y := by
  have b (i : Nat) (l : i<m+16) :
      (join 1 (m+9) z (word x o 7)).testBit i=x (o-↑(m+9:Nat)+↑i) := by
    by_cases a : i<m+9
    · have q := join_left (L:=1) (j:=0) (x:=z) (y:=word x o 7) (by decide) a
      simp only [bit,Nat.one_mul,Nat.add_zero] at q
      exact q.trans (h i a).symm
    have q := join_right (L:=1) (j:=0) (x:=z) (y:=word x o 7) (show m+9≤i by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [q,takeWord _ _ _ _ (by omega),show o+↑(i-(m+9):Nat)=o-↑(m+9:Nat)+↑i by omega]
  intro i l
  have q := clock _ _ _ _ b 8 i (by omega)
  have g := f ⟨word x o 7,pack_lt _ _⟩
  dsimp only at g
  rw [←g,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,q]
  congr 1
  omega

theorem read (h : Strip x o (m+9) z) (a : Header z m c) (i : Nat) (l : i<9) :
    x (o-9+↑i)=(token c).testBit i := by
  rw [show o-9+↑i=o-↑(m+9:Nat)+↑(m+i:Nat) by omega,h _ (by omega)]
  exact a ⟨i,l⟩

theorem load (h : Strip x o (m+9) z) (a : Header z m c) (e : East x o w) :
    East (Rule30.run x 8) (o-1) (transfer c w) := by
  have b (i : Nat) : (join 1 9 (token c) w).testBit i=x (o-9+↑i) := by
    by_cases l : i<9
    · have q := join_left (L:=1) (j:=0) (x:=token c) (y:=w) (by decide) l
      simp only [bit,Nat.one_mul,Nat.add_zero] at q
      exact q.trans (read h a i l).symm
    have q := join_right (L:=1) (j:=0) (x:=token c) (y:=w) (show 9≤i by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [q,←e,show o+↑(i-9:Nat)=o-9+↑i by omega]
  intro i
  have q := clock _ _ _ (i+17) (fun j _ => b j) 8 i (by omega)
  rw [show o-9+↑i+↑(8:Nat)=o-1+↑i by omega] at q
  exact q.symm

theorem pulse (h : Strip x o (m+9) z) (a : Header z m c) (e : East x o w) :
    Rule30.run x 8 (o-1)=call c (w%256) := by
  have b (i : Nat) (l : i<17) :
      (join 1 9 (token c) (word x o 8)).testBit i=x (o-9+↑i) := by
    by_cases r : i<9
    · have q := join_left (L:=1) (j:=0) (x:=token c) (y:=word x o 8) (by decide) r
      simp only [bit,Nat.one_mul,Nat.add_zero] at q
      exact q.trans (read h a i r).symm
    have q := join_right (L:=1) (j:=0) (x:=token c) (y:=word x o 8) (show 9≤i by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [q,takeWord _ _ _ _ (by omega),show o+↑(i-9:Nat)=o-9+↑i by omega]
  have q := clock _ _ _ _ b 8 0 (by decide)
  rw [show o-9+↑(0:Nat)+↑(8:Nat)=o-1 by omega] at q
  rw [←strip e]
  exact q.symm.trans (chart c.m c.u ⟨word x o 8,pack_lt _ _⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
