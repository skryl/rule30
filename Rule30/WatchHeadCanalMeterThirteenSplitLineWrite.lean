import Rule30.WatchHeadCanalMeterThirteenSplitLine

/-! At tick 4 all 26 cells are determined even for arbitrary
eastern data. Delaying the short case changes precisely site b+8. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
open Packet Plan.Packed
open Two (Data)
open Link (bearing near)

def row (a : Bool) : Nat → Nat
  | 0 => packed (a,true)
  | 1 => if a then 0x2d2c193 else 0x2d2dd93
  | 2 => if a then 0x25e62fc else 0x25e44fc
  | 3 => if a then 0x3c3b606 else 0x3c3ef06
  | _ => if a then 0x64930a else 0x64218a

def post (a u : Bool) := if a then 0x64930a else if u then 0x64210a else 0x64218a
def image (t z : Nat) (v : Bool) :=
  evolve (join 1 1 (Canal.clock (11+t)).toNat (join 1 26 z v.toNat)) 1 % 2^26

variable {x : Row} {p : Data} {n t : Nat} {a u : Bool}

theorem same (x : Row) (n : Nat) (q : Data) (l : t<4) :
    path x n q t=run x t := by
  have e : history (near x (bearing n)) q t=run (near x (bearing n)) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [history,update,if_neg (by omega),ih (by omega)];rfl
  funext i
  rw [path,e,Link.nearRun,near,near,show bearing n+(-bearing n+i)=i by omega]

theorem edit (x : Row) (n : Nat) (q : Data) :
    path x n q 4=trial (trial (run x 4) (bearing n+8) (!q.1)) (bearing n+6) (!q.2) := by
  have e : history (near x (bearing n)) q 4=assign (run (near x (bearing n)) 4) q := rfl
  funext i
  rw [path,e,Link.nearRun,near,assign]
  simp only [trial,near,show -bearing n+i=6 ↔ i=bearing n+6 by omega,
    show -bearing n+i=8 ↔ i=bearing n+8 by omega,show bearing n+(-bearing n+i)=i by omega]

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

theorem Start.built (h : Start x n (a,true)) (l : t≤4) :
    Has (run x t) (bearing n+1) 26 (row a t) := by
  have c : ∀v : Bool,∀j : Fin 4,∀b : Bool,
      image j.val (row v j.val) b=row v (j.val+1) := by decide +kernel
  induction t with
  | zero => exact h.2
  | succ i ih =>
    have g := h.initial (a,true) (t:=i) (by omega)
    rw [h.real] at g
    have r := literal (run x i) (bearing n)
    rw [g.current] at r
    have f := (r.append ((ih (by omega)).append (literal (run x i) _))).after (m:=26) 1 (by decide)
    have s : image i (row a i) (run x i (bearing n+1+26))=row a (i+1) := c a ⟨_,l⟩ _
    intro j m
    rw [←s,image,Nat.testBit_mod_two_pow,decide_eq_true m,Bool.true_and]
    exact f j m

theorem Start.written (h : Start x n (a,true)) (v : permitted a u) :
    Has (path x n (u,true) 4) (bearing n+1) 26 (post a u) := by
  have c : ∀j : Fin 26,(post a u).testBit j.val=
      if j.val=5 then false else if j.val=7 then !u else (row a 4).testBit j.val := by
    cases a <;> cases u <;> first | decide +kernel | simp [permitted] at v
  intro i l
  rw [edit]
  simp only [trial,Bool.not_true,show bearing n+1+↑i=bearing n+6 ↔ i=5 by omega,
    show bearing n+1+↑i=bearing n+8 ↔ i=7 by omega,←h.built (t:=4) (by decide) i l]
  exact c ⟨i,l⟩

theorem Start.delay (h : Start x n (false,true)) :
    path x n (true,true) 4=trial (run x 4) (bearing n+8) false := by
  have p := h.built (t:=4) (by decide) 5 (by decide)
  have g : run x 4 (bearing n+6)=false := by
    rw [show bearing n+6=bearing n+1+↑(5:Nat) by omega,←p];decide
  rw [edit]
  have s : trial (run x 4) (bearing n+8) false (bearing n+6)=false := by
    rw [trial,if_neg (by omega),g]
  change trial (trial (run x 4) (bearing n+8) false) (bearing n+6) false=_
  funext i
  rw [trial]
  split
  · subst i; exact s.symm
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
