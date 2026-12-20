import Rule30.BobbinRelayRailFifteenTable

/-!
Independent operands and tables on a linear instruction tape.
During a legal run all eight fields of every future instruction
are restored, with no limit on the number of instructions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Order where
  table : Table
  a : Bool
  b : Bool

abbrev Orders := Nat → Order

def Order.block (u : Order) := compile u.table u.a u.b
def Order.step (u : Order) := (u.table u.a u.b).val
def hold : Order := ⟨fun _ _ => 1,false,false⟩

def book (p : Orders) : Tape := fun k => layout (p (k/4032)).block (k%4032)
def seed (p : Orders) := Rec.concat (7 : Nat).testBit 5 (book p)
def pos (j : Nat) := 5+4032*j

def value (p : Orders) : Nat → Nat
  | 0 => 0
  | j+1 => value p j+(p j).step-1

def Legal (p : Orders) (m : Nat) := ∀ j<m,0<value p j+(p j).step

def Future (x : Tape) (p : Orders) (j : Nat) :=
  ∀ k≥j,Here x (pos k) (p k).block

structure Running (x : Tape) (p : Orders) (j : Nat) : Prop where
  current : Has x (pos j) (value p j)
  orders : Future x p j

variable {x : Tape} {p : Orders} {i j : Nat}

theorem position (j : Nat) : pos (j+1)=pos j+4032 := by unfold pos;omega

theorem specification (p : Orders) (j : Nat) : Here (seed p) (pos j) (p j).block := by
  intro t ht
  rw [Order.block,width] at ht
  rw [seed,Rec.concat,if_neg (by unfold pos;omega),book,
    show (pos j+t-5)/4032=j by unfold pos;omega,
    show (pos j+t-5)%4032=t by unfold pos;omega]

theorem initial (p : Orders) : Running (seed p) p 0 :=
  ⟨boot _,fun k _ => specification p k⟩

theorem Future.preserve (v : Future x p j) (h : Has x (pos j) i) (l : 31≤i) :
    Future (passes x 465) p j := by
  intro k hk
  have up : ∃ m,31≤m ∧ Has x (pos k) m := by
    induction hk with
    | refl => exact ⟨i,l,h⟩
    | @step k hk ih =>
      obtain ⟨m,r,w⟩ := ih
      have a := sum w (v k hk)
      rw [Order.block,width,←position] at a
      exact ⟨_,Nat.le_trans r (Nat.le_add_right _ _),a⟩
  obtain ⟨m,r,w⟩ := up
  exact againAll w (v k hk) r

theorem Running.next (r : Running x p j) (h : 0<value p j+(p j).step) :
    Running (passes x 465) p (j+1) := by
  have q : Here x (pos j) (compile (p j).table (p j).a (p j).b) :=
    r.orders j (Nat.le_refl _)
  refine ⟨?_,?_⟩
  · rw [position,value]
    exact update r.current q h
  have m := sum r.current q
  rw [width,tally,←position] at m
  have a : Future x p (j+1) := fun k hk => r.orders k (by omega)
  exact a.preserve m (by unfold Order.step at h;omega)

theorem runAll (ok : Legal p j) : Running (passes (seed p) (465*j)) p j := by
  induction j with
  | zero => exact initial p
  | succ j ih =>
    rw [show 465*(j+1)=465*j+465 by omega,passes_add]
    exact (ih fun k l => ok k (by omega)).next (ok j (by omega))

theorem exterior {m : Nat} (h : ∀ j≥m,p j=hold) (i : Nat) (l : pos m≤i) :
    seed p i=layout hold.block ((i-5)%4032) := by
  rw [seed,Rec.concat,if_neg (by unfold pos at l;omega),book,h _ (by unfold pos at l;omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
