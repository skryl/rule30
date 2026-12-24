import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPairClock

/-! Twelve cells at arrival suffice to establish two successive
writes and a four-cell output. The three easternmost sites can start
arbitrarily, subject only to the established clock invariant. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

private def cap (s p e r k l m : Bool) : Marker.Tape
  | 0 => m
  | 1 => l
  | 2 => if s then false else k
  | 3 => !s
  | 4 => true
  | 5 => s
  | 6 | 7 | 8 => true
  | 9 => !p
  | 10 => if s then e else !(p ^^ e)
  | 11 => r ^^ (if s then p || e else p && !e)
  | _ => false

private def image (x : Row) (t : Nat) (s p e r : Bool) :=
  cap s p e r (port x t 3) (port x t 4) (port x t 5)

private theorem shape {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r)
    (j : Nat) (l : j<12) :
    Marker.slice (Rule30.run x (tick s a)) (-2-↑(tick s a)+5) 0 j=
      image x (tick s a) s p e r j := by
  obtain ⟨u,v,y,z⟩ := headerAt h
  have g := landed h
  rw [←window,record,arrival,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq,
    Prod.mk.injEq,Prod.mk.injEq] at g
  obtain ⟨d,b,c,w,f,jj⟩ := g
  rw [Marker.slice,Rule30.run,
    show (-2:Int)-↑(tick s a)+5-↑(0:Nat)-↑j= -2-↑(tick s a)+(5-↑j) by omega]
  change port x (tick s a) (5-↑j)=image x (tick s a) s p e r j
  match j with
  | 0 | 1 => rfl
  | 2 =>
    cases s
    · rfl
    exact z rfl
  | 3 => exact y
  | 4 => exact v
  | 5 => exact u
  | 6 => exact d
  | 7 => exact b
  | 8 => exact c
  | 9 => exact w
  | 10 => exact f
  | 11 => exact jj
  | _+12 => omega

private theorem sample {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r)
    (i : Nat) (k : Int) (j : Nat) (eq : k=5-↑j) (l : 2*i+j<12) :
    port x (tick s a+i) k=Marker.evolve (image x (tick s a) s p e r) i j := by
  have g := Marker.cone (shape h) i j l
  rw [←Marker.physical,Marker.slice,←run_add,
    show (-2:Int)-↑(tick s a)+5-↑i-↑j= -2-↑(tick s a+i:Nat)+k by omega] at g
  exact g

def middle (s p e r : Bool) : Four :=
  if s then (r ^^ !e,!e,p,true) else (!r,p ^^ e,!p,true)

def output (s p e r : Bool) : Four :=
  (r ^^ (p && e),(if s then e else !(p ^^ e)),p ^^ s,!s)

private def stamps (v : Marker.Tape) :=
  let a := Marker.evolve v 1
  let b := Marker.evolve v 2
  let c := Marker.evolve v 3
  let d := Marker.evolve v 4
  (a 5,(b 5,b 4,b 3,b 2),(c 5,c 4,c 3,c 2),(d 3,d 2,d 1,d 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked : ∀s p e r k l m : Bool,
    stamps (cap s p e r k l m)=
      (false,(p,false,!s,true),middle s p e r,output s p e r) := by
  intro s p e r k l m
  simp only [stamps,Marker.evolve,Marker.shift,cap,Nat.reduceAdd,middle,output]
  cases s <;> cases p <;> cases e <;> cases r <;> cases k <;> cases l <;> cases m <;> rfl

def secondDock (x : Row) (t : Nat) :=
  (port x (t+3) 0,port x (t+3) 1,port x (t+3) 2,port x (t+3) 3)

def readout (x : Row) (t : Nat) :=
  (port x (t+4) 2,port x (t+4) 3,port x (t+4) 4,port x (t+4) 5)

theorem transfer {x : Row} {s p e r : Bool} {a : Nat} (h : holds x s a p e r) :
    let t := tick s a
    (firstWrite x t,dock x t,secondDock x t,readout x t)=
      (false,(p,false,!s,true),middle s p e r,output s p e r) := by
  dsimp only
  rw [firstWrite,data,dock,secondDock,readout,
    sample h 1 0 5 (by decide) (by decide),
    sample h 2 0 5 (by decide) (by decide),sample h 2 1 4 (by decide) (by decide),
    sample h 2 2 3 (by decide) (by decide),sample h 2 3 2 (by decide) (by decide),
    sample h 3 0 5 (by decide) (by decide),sample h 3 1 4 (by decide) (by decide),
    sample h 3 2 3 (by decide) (by decide),sample h 3 3 2 (by decide) (by decide),
    sample h 4 2 3 (by decide) (by decide),sample h 4 3 2 (by decide) (by decide),
    sample h 4 4 1 (by decide) (by decide),sample h 4 5 0 (by decide) (by decide)]
  exact checked s p e r (port x (tick s a) 3) (port x (tick s a) 4) (port x (tick s a) 5)

theorem used (x : Row) (t : Nat) :
    (readout x t).1=localRule (port x (t+3) 0) (port x (t+3) 1) (result x t) :=
  wire x (t+3) 2

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair
