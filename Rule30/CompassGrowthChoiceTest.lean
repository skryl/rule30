import Rule30.CompassGrowthChoiceGate

/-!
At both tests the return sender has just emptied. The two rows
agree at every ray above the selector. A raw 1 stops the first
scan there. The second passes it and reaches two more taps.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open HeadContact (Stops stops_iff Train)
open Ruler (frame same add)
open Pulse (Path)

variable (d : Deck)

def check (j : Nat) (second : Bool) : Visit := ⟨j,false,second,d.finish j⟩
def examine (j : Nat) (second : Bool) := row d (check d j second)
def hit (j k : Nat) (x : Row) :=
  let w := d.tip (d.finish j)
  Stops x w (w-d.tap k).toNat

theorem aligned (j : Nat) (s : Bool) :
    Valid d (check d j s) ∧ report d (check d j s)=(j,false,d.total j,0) := by
  have f := upper d (check d j s)
  refine ⟨⟨(d.bounds j).2.1,f⟩,?_⟩
  simp [report,check,Deck.report,Visit.point,Deck.x,Deck.y,d.fixed];omega

theorem returning (j age : Nat) (s : Bool) :
    row d ⟨j,false,s,age⟩=d.row ⟨j+1,!s,age⟩ := by
  cases s <;> simp [row,time,Visit.phase,Deck.row,Deck.time,Deck.base,d.double,
    Nat.mul_assoc,←Nat.mul_assoc]

theorem exposed (j : Nat) (s : Bool) :
    let x := examine d j s
    x (d.tap j)=false ∧ x (d.tap j+2)=true ∧
      x (d.tap (j+1))=(!s) ∧ address d j false x=(if s then j+1 else j) ∧
      Path x (d.tap (j+1)) (d.tip (d.finish j)) true := by
  have v := (aligned d j s).1
  have f : Test d (check d j s) j false := current d v (Nat.le_refl _)
  have g : Test d (check d j s) (j+1) (!s) := selector d v rfl
  refine ⟨f.bit,f.flag.trans (decide_eq_true rfl),g.bit,?_,?_⟩
  · dsimp only [address,examine]
    rw [g.bit]
    cases s <;> rfl
  have h : d.Valid ⟨j+1,!s,d.finish j⟩ := by
    refine ⟨(d.bounds j).2.1,?_⟩
    have u := d.longer j
    have w := d.longer (j+1)
    cases s <;> simp [Point.control,Deck.finish] <;> omega
  have p := d.sender h (Nat.succ_le_succ (d.longer j))
  rw [examine,check,returning]
  exact p.path

theorem stop_iff {j k : Nat} {x : Row}
    (g : Path x (d.tap k) (d.tip (d.finish j)) true) :
    hit d j k x ↔ x (d.tap k)=true := by
  let w := d.tip (d.finish j)
  have o : d.tap k<w := g.order
  change Stops x w (w-d.tap k).toNat ↔ _
  rw [stops_iff g.first (by omega),show w-↑(w-d.tap k).toNat=d.tap k by omega]
  exact and_iff_right (fun i l u => g.gap i (by omega) u)

theorem scan (j : Nat) :
    hit d j (j+1) (examine d j false) ∧
      ¬hit d j (j+1) (examine d j true) ∧ hit d j (j+3) (examine d j true) := by
  obtain ⟨_,_,a,_,b⟩ := exposed d j false
  obtain ⟨_,_,c,_,e⟩ := exposed d j true
  refine ⟨(stop_iff d b).mpr a,fun h => Bool.false_ne_true (c.symm.trans ((stop_iff d e).mp h)),?_⟩
  rw [examine,check,returning]
  have f : d.finish j≤d.finish (j+3) :=
    Nat.succ_le_succ (Nat.le_trans (d.longer _) (Nat.le_trans (d.longer _) (d.longer _)))
  have g := d.gate ⟨j+1,false,d.finish j⟩ (j+3) 0
    (Nat.lt_of_lt_of_le (d.bounds j).1 (d.bounds j).2.1) f
    (by change 4*d.period (j+1)=d.period (j+2+1)*(0+1);rw [d.double (j+2),d.double (j+1)];omega)
  exact (stop_iff d g.path).mpr g.bit

/-- In ordinary evolution the selector is the highest differing ray.
Both old balances, the marker, the upper test and the entire header
agree at the two observations. -/
theorem separated (j : Nat) :
    Rightmost (examine d j false) (examine d j true) (d.tap (j+1)) := by
  have a := (exposed d j false).2.2.1
  have b := (exposed d j true).2.2.1
  refine ⟨by rw [a,b];decide,?_⟩
  let i := d.tape.i+(j+1)
  have f (s : Bool) : examine d j s=frame (d.tape.e.phase (2^i*(if s then 4 else 3)))
      (d.finish j) := by
    rw [examine,check,returning,Deck.row,Deck.time,add]
    cases s <;> simp [Deck.base,Deck.period,Train.phase,Train.spacing,i,Nat.mul_comm,
      Nat.mul_assoc,Nat.mul_left_comm]
  rw [f,f]
  intro k h
  exact same (a:=d.tap (j+1)+1) (fun r l =>
    (d.tape.e.armed i _ r (show d.tap (j+1)<r by omega)).trans
      (d.tape.e.armed i _ r (show d.tap (j+1)<r by omega)).symm)
      _ k (by omega)

/-- At the first decision, start another transfer from the same
balances. At the second, take the first single-unit increment when
one fits, or move straight to the next level. -/
theorem branch (j : Nat) :
    report d (next d (check d j false))=(j,true,d.total j,0) ∧
    report d (next d (check d j true))=
      if 0<d.gain j then (j,false,d.total j+1,0) else (j+1,true,d.total j,0) := by
  have u (s : Bool) : report d (next d (check d j s))=
      action d j false (d.total j) 0 (examine d j s) := by
    have h := aligned d j s
    have a := update d h.1
    have x : d.x (check d j s).point=d.total j := congrArg (fun p => p.2.2.1) h.2
    have y : d.y (check d j s).point=0 := congrArg (fun p => p.2.2.2) h.2
    rw [x,y] at a
    exact a
  rw [u,u,action,action,(exposed d j false).2.2.1,(exposed d j true).2.2.1]
  simp [Deck.command,Deck.gain]
  split <;> split <;> simp <;> omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
