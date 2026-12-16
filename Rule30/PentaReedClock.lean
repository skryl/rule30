import Rule30.PentaReedCode
import Rule30.PentaVeilPatch

/-! One strictly later appointment per observed bit until exhaustion.
Once empty the reader stays at its last date and needs no new bit. -/
namespace Rule30.Penta.Reed
open Rotor.Front.Pair.Compass.Queue (Panel)
open Veil
open HiddenTile.Ivy
set_option Elab.async false

/-- The first octal 1 from the low end must be immediately
followed by another 1. Neither the program nor the job occurs here. -/
def empty (t : Nat) := decide (t%8≠0 ∧ high t%8=1)

def address (p : CTS.Program) (t : Nat) :=
  if t%8=0 then Boot.ray (width (t+2)-1)
  else rank (if left p t=0 then cursor (date p t) else width (date p t))

def cell (p : CTS.Program) (q : Panel) (x : Row) (t : Nat) :=
  q.after x t (q.tap (address p t))

def pending (p : CTS.Program) (k r : Nat) :=
  let v := Fifo.table p (k-1)
  v.getD (v.length-r) false

def update (p : CTS.Program) (T r : Nat) (b : Bool) :=
  if r=0 then pack p (T+8^(cursor T)*fee (front T)) (issue p (cursor T) b).length
  else
    let d := pending p (cursor T) r
    pack p (T+8^(width T)*(if d=b then 6 else 4)) (r-1)

def step (p : CTS.Program) (t : Nat) (b : Bool) :=
  if t%8=0 then if b then pack p (t+2) 0 else 8*t+16
  else if empty t then t else update p (date p t) (left p t) b

def walk (p : CTS.Program) (q : Panel) (x : Row) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let t := walk p q x i
    step p t (cell p q x t)

theorem raw (p : CTS.Program) (q : Panel) (x : Row) (t : Nat) :
    cell p q x t=run x (q.P*t) (q.tap (address p t)+↑(q.P*t)) := rfl

theorem stable (p : CTS.Program) (t : Nat) (b : Bool) (h : empty t=true) :
    step p t b=t := by
  have a := (of_decide_eq_true h : t%8≠0 ∧ _)
  rw [step,if_neg a.1,if_pos h]

theorem again (q : Panel) (s a z i e : Nat) (l : i≤e) :
    q.after (q.stream s) (join (e+1) z a) (q.tap (rank i)) =
      q.after (q.stream s) a (q.tap (rank i)) := by
  have d : 2^(rank i+1) ∣ 8^(e+1) := by
    rw [show (8:Nat)=2^3 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow 2 (by unfold rank;omega)
  obtain ⟨j,h⟩ := d
  rw [join,q.clock,q.clock,←Nat.add_assoc,h,Nat.mul_assoc]
  exact q.periodic _ _ _ _ (q.decreasing (by omega))

theorem top (n z t : Nat) :
    join (n+1) z (t+8^n)=join n (1+8*z) t := by
  rw [join,join,Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc,Nat.mul_add (8^n) 1,Nat.mul_one]

theorem final_iff (p : CTS.Program) {m k r : Nat} {M : Key} {w : List Bool}
    (m0 : 0<m) (l : m≤k+w.length) :
    empty (pack p (Veil.face m k M w) r)=true ↔ r=0 ∧ w=[] := by
  rw [empty,decide_eq_true_eq,and_iff_right (live p m k r M w m0 l)]
  by_cases h : r=0 ∧ w=[]
  · obtain ⟨rfl,rfl⟩ := h
    have g := (parse m k M [] l).2.1
    rw [List.length_nil,Nat.add_zero] at g
    rw [high,pack,residue,if_pos rfl,g,shift m k M _ l,top,number (spent ..),
      Nat.add_mul_mod_self_left]
    simp
  have a := clean m k r M w l (fun u v => h ⟨u,v⟩)
  rw [high,pack,number a]
  exact iff_of_false (by omega) h

end Rule30.Penta.Reed
