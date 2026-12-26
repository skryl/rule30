import Rule30.SuccinctWestDockAlarm

/-! Transport a finite packet of arbitrary width over any translate of
the blue period-67 supply. The checked table needs one 536-tick period
per entry. The theorem imposes no condition west of the packet. -/
namespace Rule30.Succinct.West.Wave.Transport
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 3200000
attribute [local irreducible] Rule30.run

def supply (s : Nat) := pattern 4 (3+↑s)
def pulse (w s a : Nat) := join 1 w a (Dock.sheet 5 >>> s)

def View (w s : Nat) (x : Row) (o : Int) (a : Nat) : Prop :=
  (∀i : Nat,i<w → x (o+↑i)=a.testBit i) ∧
  (∀i : Nat,x (o+↑w+↑i)=supply s ↑i)

variable {w s : Nat} {x : Row} {o : Int} {a : Nat}

theorem covers (h : View w s x o a) (l : s<67) (i : Nat) (b : i<w+1072) :
    (pulse w s a).testBit i=x (o+↑i) := by
  by_cases e : i<w
  · have t := join_left (L:=1) (j:=0) (x:=a) (y:=Dock.sheet 5 >>> s) (by decide) e
    simpa only [bit,Nat.one_mul,Nat.add_zero,pulse,h.1 i e] using t
  have t := join_right (L:=1) (j:=0) (x:=a) (y:=Dock.sheet 5 >>> s) (n:=w) (i:=i) (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at t
  rw [pulse,t,Nat.testBit_shiftRight,Dock.sheetBit _ _ (by omega),
    show o+↑i=o+↑w+↑(i-w:Nat) by omega,h.2]
  unfold Packet.supply supply pattern
  rw [show (3:Int)+↑(s+(i-w):Nat)=3+↑s+↑(i-w:Nat) by omega]

theorem probe (h : View w s x o a) (l : s<67) (t i : Nat) (b : i+2*t<w+1072) :
    run x t (o+↑t+↑i)=(evolve (pulse w s a) t).testBit i := by
  rw [clock x o _ _ (covers h l) t i b]
  congr 1
  omega

theorem east (h : View w s x o a) (j : Int) (b : o+↑w≤j) :
    x j=pattern 4 (3+↑s-(o+↑w)) j := by
  have z := h.2 (j-(o+↑w)).toNat
  rw [show o+↑w+↑(j-(o+↑w)).toNat=j by omega] at z
  rw [z,supply,pattern,pattern,show 3+↑s+↑(j-(o+↑w)).toNat=3+↑s-(o+↑w)+j by omega]

theorem pass (h : View w s x o a) (i : Nat) :
    run x 536 (o+536+↑w+↑i)=supply s ↑i := by
  let p : Int := 3+↑s-(o+↑w)
  have e : run x 536 (o+536+↑w+↑i)=run (pattern 4 p) 536 (o+536+↑w+↑i) :=
    light_cone fun j l _ => east h j (by omega)
  have r := Packet.drift p 67
  rw [e,r,supply,pattern,pattern]
  change Barrier.blue.testBit (((p+67+(o+536+↑w+↑i))%67).toNat) =
    Barrier.blue.testBit ((((3:Int)+↑s+↑i)%67).toNat)
  congr 2
  unfold p
  omega

theorem rotate {b : Nat} (h : View w s x o a) (l : s<67)
    (e : evolve (pulse w s a) 536 % 2^w=b) :
    View w s (run x 536) (o+536) b := by
  refine ⟨fun i li => ?_,pass h⟩
  rw [←e,Nat.testBit_mod_two_pow,decide_eq_true li,Bool.true_and]
  exact probe h l 536 i (by omega)

def Loop (w s n : Nat) (code : Nat → Nat) : Prop :=
  code n=code 0 ∧ ∀i : Fin n,evolve (pulse w s (code i.val)) 536 % 2^w=code (i.val+1)

variable {n : Nat} {code : Nat → Nat}

theorem lap (h : View w s x o (code 0)) (l : s<67) (f : Loop w s n code) :
    View w s (run x (536*n)) (o+↑(536*n:Nat)) (code 0) := by
  have z (j : Nat) (b : j≤n) :
      View w s (run x (536*j)) (o+↑(536*j:Nat)) (code j) := by
    induction j with
    | zero =>
      rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero]
      exact h
    | succ j ih =>
      have g := rotate (ih (by omega)) l (f.2 ⟨j,b⟩)
      rw [←run_add,show o+↑(536*j:Nat)+536=o+↑(536*(j+1):Nat) by omega,
        show 536*j+536=536*(j+1) by omega] at g
      exact g
  have r := z n (by omega)
  rw [f.1] at r
  exact r

theorem cruise (h : View w s x o a) (l : s<67) (f : Loop w s n code)
    (e : code 0=a) (k : Nat) :
    View w s (run x (536*n*k)) (o+↑(536*n*k:Nat)) a := by
  subst a
  induction k with
  | zero => rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero];exact h
  | succ k ih =>
    have z := lap ih l f
    rw [Nat.mul_succ (536*n) k,Int.natCast_add,←Int.add_assoc,run_add]
    exact z

end Rule30.Succinct.West.Wave.Transport
