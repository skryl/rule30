import Rule30.MovingReelArch

/-! Repeat the same outgoing step and arbitrary programmed return
forever. One eventually periodic western field works for all eight
input triples and every choice of eastern continuation. -/
namespace Rule30.MovingReel
open CyclicScan hiding right
open Routing.Op (LeftEq Pins)
open Diagonal.Packets.Spatial (determines)
open Diagonal.Packets.Ground (right)

def stockpile (f : Twin.Update) (p : List Bool) : Nat → Row
  | 0 => fun _ => false
  | n+1 => arch f p (stockpile f p n)

def railField (f : Twin.Update) (p : List Bool) : Row := fun i => stockpile f p ((-i).toNat+1) i

def yard (f : Twin.Update) (p : List Bool) (s : Register) (e : Row) :=
  assign (fun i => if i<0 then railField f p i else e i) 0 s.a s.b s.c

def Yard (x : Row) (f : Twin.Update) (p : List Bool) (s : Register) :=
  LeftEq x (railField f p) ∧ s.placed x

def progress (f : Twin.Update) (p : List Bool) (s : Register) : Nat → Register
  | 0 => s
  | k+1 => returning f p (progress f p s k)

theorem duration.pos (p : List Bool) : 0<duration p := by unfold duration period;omega

theorem stockpile.stable (f : Twin.Update) (p : List Bool) (m n : Nat) :
    Pins (stockpile f p m) (min m n) (stockpile f p n) := by
  induction m generalizing n with
  | zero => intro i l u;omega
  | succ m ih =>
    cases n with
    | zero => intro i l u;omega
    | succ n =>
      rw [stockpile,stockpile]
      intro i l u
      exact arch.same f p (ih n) i (by have := duration.pos p;omega) u

theorem railField.load (f : Twin.Update) (p : List Bool) :
    LeftEq (railField f p) (arch f p (railField f p)) := by
  intro i l
  have z : Pins (stockpile f p (-i).toNat) (-i).toNat (railField f p) := by
    intro j u v
    exact stockpile.stable f p _ ((-j).toNat+1) j (by omega) v
  rw [railField,stockpile]
  exact arch.same f p z i (by omega) l

variable {p q : List Bool} {x y : Row} {s r : Register} {f : Twin.Update}

theorem yard.installed (f : Twin.Update) (p : List Bool) (s : Register) (e : Row) :
    Yard (yard f p s e) f p s := by
  constructor
  · intro i l
    rw [yard,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos l]
  have a := rawHolds (yard f p s e)
  simp [yard,assign] at a
  exact a

theorem yard.east (f : Twin.Update) (p : List Bool) (s : Register) (e : Row)
    (i : Int) (u : 2<i) : yard f p s e i=e i := by
  rw [yard,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem Yard.trip (g : Yard x f p s) : Arch x (railField f p) f p s :=
  ⟨g.1.trans (railField.load f p),g.2⟩

theorem Yard.each (g : Yard x f p s) (k : Nat) :
    Yard (run x (duration p*k)) f p (progress f p s k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,progress]
    exact ih.trip.returns

theorem Yard.visit (g : Yard x f p s) (k : Nat) :
    let u := progress f p s k
    let t := duration p*k
    run x t 0=u.c ∧ run x t 1=(!u.b) ∧ run x t 2=(!u.a) ∧ run x (t+14) (-6)=u.answer := by
  have e := (g.each k).trip
  obtain ⟨a,b,c⟩ := Register.cells e.data
  dsimp only
  rw [run_add]
  exact ⟨a,b,c,e.result.1⟩

theorem Yard.stops (g : Yard x f (q++p) s) (k : Nat) :
    Inbound (run x (duration (q++p)*k+(farTime (q++p)+10*q.length))) (railField f (q++p)) p
      (coming q ((progress f (q++p) s k).advance f)) := by
  rw [run_add]
  exact Arch.along q (g.each k).trip

theorem yard.west (f : Twin.Update) (p : List Bool) :
    ∃ u d : Nat,0<d ∧ ∀s e,∀ i≤(-1:Int)-u,yard f p s e (i-d)=yard f p s e i := by
  let x := yard f p (save false) (fun _ => false)
  have h : Yard x f p (save false) := yard.installed _ _ _ _
  have a := determines (r:=x) (a:=(-1:Int)-↑(duration p))
    (d:=duration p) (duration.pos p) (s:=0) (t:=duration p) (by omega) (by
      intro i l
      rw [right,right,h.trip.returns.1 _ (by omega),Int.natCast_zero,Int.add_zero,run,
        h.1 _ (by omega)])
  obtain ⟨u,d,l,_,g⟩ := a.repeats
  refine ⟨duration p+u,d,l,?_⟩
  intro s e i j
  have w := ((yard.installed f p s e).1.trans h.1.symm)
  exact (w _ (by omega)).trans ((g i (by omega)).trans (w i (by omega)).symm)

end Rule30.MovingReel
