import Rule30.TwoSixValveRotorMachine

/-!
Read a whole configuration from one row. The active pointer is
one-hot. In each counter, the separate low site represents one
unit and the binary field counts all other units. This redundant
representation lets each arithmetic change happen in one cell.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Packet (evolve)

def pc (t : Nat) (q : Ray.Label 5) : Nat :=
  match t with
  | 0 => if q=0 then 0 else 11
  | 6 => if q=1 then 8 else if q=2 then 2 else 11
  | 7 => if q=0 then 8 else if q=3 then 2 else if q=4 then 0 else 11
  | _ => if q=2 then 2 else if q=5 then 8 else 11

def lowX (t : Nat) := if t=6 ∨ t=7 then 6- (t-6) else 8
def lowY (t : Nat) := if t=6 then 1 else if t=7 then 3 else 4

def Shows (u : Row) (t : Nat) (c : Ray.State 5) :=
  (∀ q, u (pc t q)=decide (q=c.pc)) ∧
  ∃ a b w, Tape u a b w ∧
    c.x=a+(u (lowX t)).toNat ∧ c.y=b+(u (lowY t)).toNat

def control (t : Nat) (x y : Bool) : Ray.Label 5 :=
  match t with
  | 0 => 0
  | 6 => if x then 1 else 2
  | 7 => if x then (if y then 3 else 4) else 0
  | _ => if x then 5 else 2

def X (t : Nat) (x : Bool) := if t=6 ∨ t=7 then false else x
def Y (t : Nat) (x y : Bool) := if t=7 ∨ t=8 then (!x && y) else y

private theorem display (t : Nat) (p : Checkpoint t) (x y : Bool)
    (g : t=8 → x=true → y=true) :
    let v := evolve (code x y) t
    (∀ q, v.testBit (pc t q)=decide (q=control t x y)) ∧
      v.testBit (lowX t)=X t x ∧ v.testBit (lowY t)=Y t x y := by
  rcases p with rfl|rfl|rfl|rfl <;> decide +revert +kernel

variable {t x y w : Nat} {u : Row} {c d : Ray.State 5}

theorem Shows.unique (h : Shows u t c) (g : Shows u t d) : c=d := by
  obtain ⟨p,a,b,n,r,e,f⟩ := h
  obtain ⟨k,a',b',n',l,v,z⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := r.unique l
  have q := (p c.pc).symm.trans (k c.pc)
  rw [decide_eq_true rfl,eq_comm,decide_eq_true_eq] at q
  cases c;cases d
  simp_all

def shown (t x y : Nat) : Ray.State 5 :=
  ⟨control t (positive x) (positive y),
    x-1+(X t (positive x)).toNat,y-1+(Y t (positive x) (positive y)).toNat⟩

theorem Installed.shows (h : Installed u x y w) (p : Checkpoint t) (g : t=8 → Live x y) :
    Shows (frame u t) t (shown t x y) := by
  obtain ⟨e,f,r⟩ := display t p (positive x) (positive y)
    (fun l q => decide_eq_true (g l (of_decide_eq_true q)))
  have q (i : Nat) := (h.head.phase t i).trans
    (show (evolve (code (positive x) (positive y)) (t%64)).testBit i=
      (evolve (code (positive x) (positive y)) t).testBit i by
      rw [Nat.mod_eq_of_lt (by unfold Checkpoint at p;omega)])
  exact ⟨fun j => (q _).trans (e j),_,_,_,h.visible p,
    by simp only [shown,q,f],by simp only [shown,q,r]⟩

theorem value (n : Nat) : n-1+(positive n).toNat=n := by
  cases n <;> simp [positive]

theorem opening (x y : Nat) : shown 0 x y=start x y := by
  simp [shown,X,Y,control,value,start]

theorem test (x y : Nat) : shown 6 x y=first x y := by
  simp [shown,X,Y,control,value,first]

theorem charge (x y : Nat) : shown 7 x y=second x y := by
  cases x <;> simp [shown,X,Y,control,value,second,positive]
  all_goals cases y <;> simp

theorem raised (x y : Nat) : shown 8 x y=third x y := by
  cases x <;> simp [shown,X,Y,control,value,third,positive]
  all_goals cases y <;> simp

end Rule30.Two.Six.Valve.Rotor
