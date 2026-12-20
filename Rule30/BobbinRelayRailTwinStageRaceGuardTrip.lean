import Rule30.BobbinRelayRailTwinStageRaceGuardTable

/-!
Raising the actual underflow cell during a positive decrement makes
the next gate see a fresh zero in place of the entire old count.
The trial changes one physical cell and preserves the suffix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Trip

def high := (Repeat.manyBits ((pulse.reverse.take 3).reverse) clearBits) ^^^ 16

theorem highTable :
    examine 193 high ((pulse.reverse.take 3).reverse ++ [cold]) (pulse.reverse.drop 3)
      (trail.reverse ++ Turn.lead false)=true := by
  decide +kernel

variable {x y s : Tape} {n i : Nat} {a : Bool}

def test (x : Tape) (n : Nat) (v : Bool) := replace (steps x 3) (n+4) v

theorem changed (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load false s) :
    Primed (steps (test x n true) 132) (n+195) pulse 0 (Turn.lead false) ∧
    drop (steps (test x n true) 132) (n+195)=s := by
  let y := test x n true
  have same : ∀j<n,steps x 3 j=y j := fun j hj => (if_neg (show j≠n+4 by omega)).symm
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
  have w : Window x n 195 clearBits.testBit := fun j hj => (congrFun d j).trans (if_pos hj)
  have win : Window y n 195 high.testBit := by
    intro j hj
    have u : steps x 3 (n+j)=(Repeat.manyBits ((pulse.reverse.take 3).reverse) clearBits).testBit j := by
      change drop (steps x 3) n j=_
      rw [Repeat.before,e.1,fillLocalMany (x:=drop x n) (y:=clearBits.testBit) w _ j hj,Repeat.many_ok]
    by_cases l : j=4
    · subst j
      exact (if_pos rfl).trans (by decide +kernel)
    change replace (steps x 3) (n+4) true (n+j)=_
    rw [replace,if_neg (by omega),u,high,Nat.testBit_xor]
    have off : (16:Nat).testBit j=false := by
      by_cases z : 5≤j
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 16<2^5)
          (Nat.pow_le_pow_right (by decide) z))
      have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases t with rfl|rfl|rfl|rfl <;> decide
    rw [off,Bool.xor_false]
  obtain ⟨u,v⟩ := Live.split (examine_ok hn win past (agree hn e.2 same) highTable)
  have r : trace (steps y 132) (n+195) 132=trail := u
  refine ⟨⟨rfl,?_,rfl,v⟩,?_⟩
  · exact (At.take (a:=pulse.take 4) (b:=trail.drop 4) u).1
  have t : drop y (n+195)=drop (steps x 3) (n+195) :=
    funext fun j => if_neg (show n+195+j≠n+4 by omega)
  have orig := (execute hn h d).2
  have z := Renew.prefixTrain (r:=9) (AndWave.exactFront (advance hn h (b:=false) w)) (by omega)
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

theorem abort (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=pairLoad false false s) :
    let y := test x n true
    Primed (steps y 627) (n+908) pulse 0 (Turn.lead false) ∧
    steps y 628 (n+908)=true ∧ steps y 630 (n+912)=true ∧
    drop (steps y 627) (n+908)=order false true s := by
  obtain ⟨u,e⟩ := changed hn p h d
  have r := arithmetic (i:=0) (b:=false) (by omega) u e (by decide)
  have f := alarm (by omega) r.1 r.2
  have q := (contact r.1 r.2).1
  rw [←steps_add] at r
  rw [←steps_add,←steps_add] at f q
  exact ⟨r.1,q,f,r.2⟩

theorem physical (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=pairLoad false false s) :
    Rule30.run (row x) 3 (3-↑(n+4))=false ∧
    Rule30.run (row x) 633 (633-↑(n+912))=false ∧
    Rule30.run (Rec.trial (row x) 3 (3-↑(n+4)) true) 630 (633-↑(n+912))=true := by
  have g := alarm hn h (b:=false) (s:=tail false (order false true s)) d
  obtain ⟨v,e⟩ := update hn h (b:=false) (u:=false) (s:=order false true s) d (Nat.zero_le _)
  have f := alarm (by omega) v e
  change steps (steps x 630) 3 (n+912)=((i==0) && !false) at f
  rw [←steps_add,←run_eq,show (i==0)=false by simp [show i≠0 by omega]] at f
  rw [←run_eq,show (i==0)=false by simp [show i≠0 by omega]] at g
  have c := Rec.placed x (n+4) 3 true 633 (n+912) (by decide)
  rw [Rec.edited,run_eq _ 3,run_eq] at c
  refine ⟨?_,?_,?_⟩
  · simpa only [atTime,Cascade.frame,Int.zero_add] using g
  · simpa only [atTime,Cascade.frame,Int.zero_add] using f
  exact c.symm.trans (abort hn p h d).2.2.1

end Trip
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
