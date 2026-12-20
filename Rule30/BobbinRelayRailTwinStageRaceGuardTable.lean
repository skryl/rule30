import Rule30.BobbinRelayRailTwinStageRaceGuardAlarm

/-!
Each unmodified instruction has cells computing all sixteen Boolean
tables of the live zero predicate and command bit. The offset for
each function is fixed, independent of both inputs and the marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Table

def spot : Fin 16 → Nat × Nat
  | 0 => (0,5)
  | 1 => (7,10)
  | 2 => (3,4)
  | 3 => (0,3)
  | 4 => (9,11)
  | 5 => (2,0)
  | 6 => (3,3)
  | 7 => (9,9)
  | 8 => (5,7)
  | 9 => (4,5)
  | 10 => (1,0)
  | 11 => (8,11)
  | 12 => (0,12)
  | 13 => (10,8)
  | 14 => (5,4)
  | _ => (0,0)

def value (g : Fin 16) (z b : Bool) := g.val.testBit (z.toNat+2*b.toNat)
def code (f : Bool → Bool → Bool) : Fin 16 :=
  ⟨(f false false).toNat+2*(f true false).toNat+4*(f false true).toNat+8*(f true true).toNat,
    by
      have e (b : Bool) : b.toNat≤1 := by cases b <;> decide
      have := e (f false false)
      have := e (f false true)
      have := e (f true false)
      have := e (f true true)
      omega⟩
def word (a z b : Bool) (d : Nat) := Repeat.manyBits ((front a z).take d).reverse (bits b)
def probe (g : Fin 16) (a z b : Bool) :=
  if (spot g).1=10 then (Repeat.nextBits cold (word a z b 9)).testBit (spot g).2
  else (word a z b (spot g).1).testBit (spot g).2

theorem complete (f : Bool → Bool → Bool) (z b : Bool) :
    value (code f) z b=f z b := by
  simp only [value,code]
  cases z <;> cases b <;> cases f false false <;> cases f false true <;>
    cases f true false <;> cases f true true <;> rfl

theorem check (g : Fin 16) (a z b : Bool) :
    (spot g).1≤10 ∧ (spot g).2<195 ∧ ((spot g).1=10 → (spot g).2=8) ∧
    probe g a z b=value g z b := by decide +revert +kernel

variable {x s : Tape} {n i : Nat} {a b : Bool}

theorem image (h : Primed x n pulse (15*i) (Turn.lead a)) (d : drop x n=load b s)
    {t : Nat} (l : t≤9) :
    Window (steps x t) n 195 (word a (i==0) b t).testBit := by
  let v := front a (i==0)
  have q : t≤v.length := by
    have e (a z : Bool) : 9≤(front a z).length := by cases a <;> cases z <;> decide
    exact Nat.le_trans l (e _ _)
  have r := source h
  have f : Future x n ((v.take t).reverse.reverse ++ v.drop t) := by
    rw [List.reverse_reverse,List.take_append_drop]
    exact r
  have p := (Live.split f).1
  rw [At,List.length_reverse,List.length_take,Nat.min_eq_left q] at p
  have w : ∀j<195,drop x n j=(bits b).testBit j := fun j hj => (congrFun d j).trans (if_pos hj)
  intro j hj
  change drop (steps x t) n j=_
  rw [Repeat.before,p,fillLocalMany w _ j hj,Repeat.many_ok];rfl

theorem eval (h : Primed x n pulse (15*i) (Turn.lead a)) (d : drop x n=load b s)
    (g : Fin 16) :
    steps x (spot g).1 (n+(spot g).2)=value g (i==0) b := by
  obtain ⟨p,l,r,t⟩ := check g a (i==0) b
  rw [←t,probe]
  split
  · rename_i e
    rw [r e,e,←Repeat.next_ok]
    have w := image h d (t:=9) (by decide)
    change push (steps x 9) (n+6+2)=push _ (6+2)
    rw [push,push,Nat.add_assoc,Nat.add_assoc n 6 1,w _ (by omega),w _ (by omega),w _ (by omega)]
  exact image h d (by omega) _ l

theorem all (h : Primed x n pulse (15*i) (Turn.lead a)) (d : drop x n=load b s)
    (f : Bool → Bool → Bool) :
    steps x (spot (code f)).1 (n+(spot (code f)).2)=f (i==0) b :=
  (eval h d _).trans (complete _ _ _)

end Table
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
