import Rule30.ForwardLoomBraidDuplexPeriod

/-! Diagnostic one-cell edits at the intermediate output. A fixed
32-bit mask records exactly which five-input windows have a changed
second output seven ticks later. -/
namespace Rule30.ForwardLoom.Braid.Duplex
open Routing.Op (LeftEq)
open Packet (Has evolve)

def sensitive (a b c d e : Bool) :=
  (0xa666a626:Nat).testBit (16*a.toNat+8*b.toNat+4*c.toNat+2*d.toNat+e.toNat)

def pulse (x : Row) (i : Int) := edit x i (!x i)

set_option maxHeartbeats 6000000 in
theorem table : ∀s a b c d e : Bool,∀z : Fin 8,
    (evolve ((evolve (cone s a b c d e z.val) 2) ^^^ 2^27) 7).testBit 20=
      ((!twice a b c d e) ^^ sensitive a b c d e) := by decide +kernel

theorem inject {x : Row} {v : Nat} (h : Has x (-19) 35 v) :
    Has (pulse x 8) (-19) 35 (v ^^^ 2^27) := by
  intro i l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h i l,pulse,edit]
  by_cases a : i=27
  · subst i
    simp
  simp [Ne.symm a,show (8:Int)≠ -19+↑i by omega]

theorem responds {x y : Row} {s a b c d e : Bool}
    (l : LeftEq x (instruction s y)) (h : Holds x a b c d e) :
    run (pulse (run x 2) 8) 7 8=(run x 9 8 ^^ sensitive a b c d e) := by
  obtain ⟨z,r⟩ := localCone l h
  have step := inject (r.after 2 (m:=35) (by decide))
  have g := step.after 7 (m:=21) (by decide) 20 (by decide)
  rw [(turn l h).2.1]
  exact g.symm.trans (table s a b c d e z)

theorem pulseView (x : Row) (j : Int) : pulse (view x j) 8=view (pulse x (j+8)) j := by
  funext i
  simp only [pulse,view,edit]
  split <;> split <;> first | rfl | omega

theorem response (p : Plan) (e : Row) (k : Nat) :
    let x := board p e
    let i := site k-28
    run (pulse (run x (12*k+50)) i) 7 i=(run x (12*k+57) i ^^
      sensitive (p k) (p (k+1)) (p (k+2)) (p (k+3)) (p (k+4))) := by
  obtain ⟨l,h⟩ := runAll p e (k+4)
  have z := responds (s:=p (k+4+1)) (l.trans (installed p (k+4))) h
  rw [show k+4+1=k+1+4 by omega,show k+4+2=k+2+4 by omega,
    show k+4+3=k+3+4 by omega,future,future,future,future,
    atTurn,view_run,pulseView,view_run,view_run,view,view,←run_add,←run_add,
    show 12*(k+4)+2=12*k+50 by omega,show 12*(k+4)+9=12*k+57 by omega,
    show site (k+4)+8=site k-28 by unfold site;omega] at z
  exact z

end Rule30.ForwardLoom.Braid.Duplex
