import Rule30.BobbinLogicTailReturn

/-! No four-high terminal in the two-arm layout survives the
periodic escape check. Split the finite enumeration to bound
the memory used by each kernel reduction. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Escape
open Ages.Fold (spell image root)
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem each {P : Digit → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) :
    ∀i,P i := by
  intro i
  have t := (show ∀j : Digit,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i
  rcases t with rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem t00 : ∀j k l, checked (spell 0 [0,j,k,l])=false := by decide +kernel
private theorem t01 : ∀j k l, checked (spell 0 [1,j,k,l])=false := by decide +kernel
private theorem t02 : ∀j k l, checked (spell 0 [2,j,k,l])=false := by decide +kernel
private theorem t03 : ∀j k l, checked (spell 0 [3,j,k,l])=false := by decide +kernel
private theorem t04 : ∀j k l, checked (spell 0 [4,j,k,l])=false := by decide +kernel
private theorem t0 : ∀i j k l, checked (spell 0 [i,j,k,l])=false :=
  each t00 t01 t02 t03 t04

private theorem t10 : ∀j k l, checked (spell 1 [0,j,k,l])=false := by decide +kernel
private theorem t11 : ∀j k l, checked (spell 1 [1,j,k,l])=false := by decide +kernel
private theorem t12 : ∀j k l, checked (spell 1 [2,j,k,l])=false := by decide +kernel
private theorem t13 : ∀j k l, checked (spell 1 [3,j,k,l])=false := by decide +kernel
private theorem t14 : ∀j k l, checked (spell 1 [4,j,k,l])=false := by decide +kernel
private theorem t1 : ∀i j k l, checked (spell 1 [i,j,k,l])=false :=
  each t10 t11 t12 t13 t14

private theorem t20 : ∀j k l, checked (spell 2 [0,j,k,l])=false := by decide +kernel
private theorem t21 : ∀j k l, checked (spell 2 [1,j,k,l])=false := by decide +kernel
private theorem t22 : ∀j k l, checked (spell 2 [2,j,k,l])=false := by decide +kernel
private theorem t23 : ∀j k l, checked (spell 2 [3,j,k,l])=false := by decide +kernel
private theorem t24 : ∀j k l, checked (spell 2 [4,j,k,l])=false := by decide +kernel
private theorem t2 : ∀i j k l, checked (spell 2 [i,j,k,l])=false :=
  each t20 t21 t22 t23 t24

private theorem t30 : ∀j k l, checked (spell 3 [0,j,k,l])=false := by decide +kernel
private theorem t31 : ∀j k l, checked (spell 3 [1,j,k,l])=false := by decide +kernel
private theorem t32 : ∀j k l, checked (spell 3 [2,j,k,l])=false := by decide +kernel
private theorem t33 : ∀j k l, checked (spell 3 [3,j,k,l])=false := by decide +kernel
private theorem t34 : ∀j k l, checked (spell 3 [4,j,k,l])=false := by decide +kernel
private theorem t3 : ∀i j k l, checked (spell 3 [i,j,k,l])=false :=
  each t30 t31 t32 t33 t34

private theorem t400 : ∀k l, checked (spell 4 [0,0,k,l])=false := by decide +kernel
private theorem t401 : ∀k l, checked (spell 4 [0,1,k,l])=false := by decide +kernel
private theorem t402 : ∀k l, checked (spell 4 [0,2,k,l])=false := by decide +kernel
private theorem t403 : ∀k l, checked (spell 4 [0,3,k,l])=false := by decide +kernel
private theorem t404 : ∀k l, checked (spell 4 [0,4,k,l])=false := by decide +kernel
private theorem t40 : ∀j k l, checked (spell 4 [0,j,k,l])=false :=
  each t400 t401 t402 t403 t404
private theorem t41 : ∀j k l, checked (spell 4 [1,j,k,l])=false := by decide +kernel
private theorem t420 : ∀k l, checked (spell 4 [2,0,k,l])=false := by decide +kernel
private theorem t421 : ∀k l, checked (spell 4 [2,1,k,l])=false := by decide +kernel
private theorem t422 : ∀k l, checked (spell 4 [2,2,k,l])=false := by decide +kernel
private theorem t423 : ∀k l, checked (spell 4 [2,3,k,l])=false := by decide +kernel
private theorem t424 : ∀k l, checked (spell 4 [2,4,k,l])=false := by decide +kernel
private theorem t42 : ∀j k l, checked (spell 4 [2,j,k,l])=false :=
  each t420 t421 t422 t423 t424
private theorem t43 : ∀j k l, checked (spell 4 [3,j,k,l])=false := by decide +kernel
private theorem t44 : ∀j k l, checked (spell 4 [4,j,k,l])=false := by decide +kernel
private theorem t4 : ∀i j k l, checked (spell 4 [i,j,k,l])=false :=
  each t40 t41 t42 t43 t44

theorem four : ∀p i j k l, checked (spell p [i,j,k,l])=false :=
  each t0 t1 t2 t3 t4

theorem minimum {m t : Tape} (h : ∀b,Key b m t) : 5≤Energy.mass t := by
  have r := necessary h
  have l := Clock.minimum h
  rw [←Energy.mass.length t 0] at l ⊢
  change 4≤(image t).length at l
  change 5≤(image t).length
  generalize root t=p at r
  generalize image t=w at r l ⊢
  by_cases z : w.length=4
  · rcases w with _|⟨i,_|⟨j,_|⟨k,_|⟨u,_|⟨a,v⟩⟩⟩⟩⟩ <;> simp at z
    rw [four] at r;contradiction
  omega

theorem echo {c v : Program} (k : Ages.Fold.Echoes c v) : 5≤Energy.mass c.last := by
  apply minimum (m:=c.middle)
  intro b
  obtain ⟨a,t⟩ := k (some b)
  have p : Drift.Sends (Direct.passive (some b) 0 1) [2] (Direct.passive (some b) 0 1)
      (Action.rep [2] 5) := Direct.push (some b) 0 1 1
  cases b
  · exact returning (s:=(Ages.A false).tail) (Ages.head false) (Ages.bulk false) a.1 p t
  · exact returning (s:=(Ages.A true).tail) (Ages.head true) (Ages.bulk true) a.1 p t

theorem literal {c v : Program} (k : Direct.Echoes c v) : 5≤Energy.mass c.last :=
  echo (v:=v) (Ages.Fold.ofExact k)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Escape
