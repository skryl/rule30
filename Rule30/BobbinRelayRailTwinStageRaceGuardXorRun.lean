import Rule30.BobbinRelayRailTwinStageRaceGuardXor

/-!
The SET result at tick three directly controls a complete downstream
reset or preservation of any positive count on a common continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x y s : Tape} {n i : Nat} {a : Bool}

def test (x : Tape) (n : Nat) (v : Bool) := replace (steps x 3) (n+3) v

theorem changed (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load true s) :
    Primed (steps (test x n false) 132) (n+195) pulse 0 (Turn.lead true) ∧
    drop (steps (test x n false) 132) (n+195)=s := by
  let y := test x n false
  have same : ∀j<n,steps x 3 j=y j := fun j hj => (if_neg (show j≠n+3 by omega)).symm
  have e : trace (steps x 3) n 3=(pulse.reverse.take 3).reverse ∧
      Future (steps x 3) n (pulse.reverse.drop 3) := by
    have t := source h
    rw [front,if_neg (by simp [show i≠0 by omega])] at t
    exact Live.split (u:=(pulse.reverse.take 3).reverse) (a:=pulse.reverse.drop 3) t
  have past : trace y n 4=(pulse.reverse.take 3).reverse ++ [cold] := by
    rw [launch (x:=y) (y:=steps x 3) (fun j l => (same j l).symm),←launch (x:=steps x 3)
      (y:=steps x 3) (fun j _ => rfl)]
    rw [show 4=3+1 by decide,Profile.join,e.1,reverse_cancel]
    have c : state x n=cold := (List.cons.inj h.incoming).1
    rw [trace,c];rfl
  have w : Window x n 195 setBits.testBit := fun j hj => (congrFun d j).trans (if_pos hj)
  have win : Window y n 195 low.testBit := by
    intro j hj
    have u : steps x 3 (n+j)=(Repeat.manyBits ((pulse.reverse.take 3).reverse) setBits).testBit j := by
      change drop (steps x 3) n j=_
      rw [Repeat.before,e.1,fillLocalMany (x:=drop x n) (y:=setBits.testBit) w _ j hj,Repeat.many_ok]
    by_cases l : j=3
    · subst j
      exact (if_pos rfl).trans (by decide +kernel)
    change replace (steps x 3) (n+3) false (n+j)=_
    rw [replace,if_neg (by omega),u,low,Nat.testBit_xor]
    have off : (8:Nat).testBit j=false := by
      by_cases z : 4≤j
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 8<2^4)
          (Nat.pow_le_pow_right (by decide) z))
      have t : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases t with rfl|rfl|rfl <;> decide
    rw [off,Bool.xor_false]
  obtain ⟨u,v⟩ := Live.split (examine_ok hn win past (agree hn e.2 same) lowTable)
  have r : trace (steps y 132) (n+195) 132=trail := u
  refine ⟨⟨rfl,?_,rfl,v⟩,?_⟩
  · exact (At.take (a:=pulse.take 4) (b:=trail.drop 4) u).1
  have t : drop y (n+195)=drop (steps x 3) (n+195) :=
    funext fun j => if_neg (show n+195+j≠n+3 by omega)
  have orig := (execute hn h d).2
  have z := Renew.prefixTrain (r:=9) (AndWave.exactFront (advance hn h (b:=true) w)) (by omega)
  have prior : trace (steps (steps x 3) 132) (n+195) 132=trail := by
    change trace (steps x 135) (n+195) 135=train pulse [] 9 at z
    rw [show (135:Nat)=132+3 by decide,Profile.join] at z
    rw [←steps_add]
    exact (At.take (x:=steps x 135) (n:=n+195) (a:=trail)
      (b:=(train pulse [] 9).drop 132) z).1
  rw [show (135:Nat)=3+132 by decide,steps_add,Repeat.before,prior] at orig
  change drop (steps y 132) (n+195)=s
  rw [Repeat.before,r,t]
  exact orig

theorem trial (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load true s) (v : Bool) :
    Primed (steps (test x n v) 132) (n+195) pulse (15*(if v then i else 0)) (Turn.lead true) ∧
    drop (steps (test x n v) 132) (n+195)=s := by
  cases v
  · exact changed hn p h d
  have eq : steps x 3 (n+3)=true := by
    rw [(actual hn h d).2.2.2.2,show (i==0)=false by simp [show i≠0 by omega]]
    rfl
  have same : test x n true=steps x 3 := by
    funext j
    rw [test,replace]
    split
    · subst j;exact eq.symm
    rfl
  rw [same,←steps_add]
  exact execute hn h d

theorem clocked (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load true s) (v : Bool) :
    Rule30.run (Rec.trial (row x) 3 (3-↑(n+3)) v) 132
      (135-↑(n+194))=v := by
  have f := AndWave.exactFront (trial hn p h d v).1
  rw [show n+195=n+194+1 by omega] at f
  have z := forward_sample (r:=0) f (by omega)
  rw [run_eq] at z
  have e := Rec.placed x (n+3) 3 v 135 (n+194) (by decide)
  rw [Rec.edited,run_eq _ 3,run_eq] at e
  refine e.symm.trans (z.trans ?_)
  cases v
  · rfl
  exact bne_iff_ne.mpr (by simp;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
