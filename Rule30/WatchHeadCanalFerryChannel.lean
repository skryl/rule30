import Rule30.WatchHeadCanalFerryResult

/-! The entire suffix can change at every tick. Only a small
phase-dependent neighborhood around the register is protected.
The table lists the possible words at the right end of the
protected region, separately for a stored zero and one. -/
namespace Rule30.Cable.Ferry.Channel
open Center.Reverse (word short)
open Dual.Guard (move splitWord same)
open Watched.Control.Motion.Vault.Ray (walk)

def width : Nat → Nat
  | 0 => 23
  | 1 => 22
  | 2 => 21
  | 3 => 21
  | 4 => 19
  | 5 => 17
  | 6 => 15
  | 7 => 15
  | 8 => 13
  | 9 => 13
  | 10 => 11
  | 11 => 9
  | _ => 0

def states : Nat → Bool → List Nat
  | 0, false => [0x4f5d7]
  | 0, true => [0x44f5d7]
  | 1, false => [0x78a28, 0x278a28]
  | 1, true => [0x378a28]
  | 2, false => [0x46db6, 0x146db6, 0x1c6db6]
  | 2, true => [0x86db6]
  | 3, false => [0x35249, 0x75249, 0xb5249, 0x135249, 0x175249, 0x1b5249, 0x1f5249]
  | 3, true => [0xe5249, 0x165249, 0x1e5249]
  | 4, false => [0xafff, 0x2afff, 0x4afff, 0x6afff]
  | 4, true => [0x1efff]
  | 5, false => [0xd000, 0x15000, 0x1d000]
  | 5, true => [0x11000]
  | 6, false => [0x2c00]
  | 6, true => [0x5c00]
  | 7, false => [0x3300, 0x5300, 0x7300]
  | 7, true => [0x2300, 0x6300]
  | 8, false => [0xec0]
  | 8, true => [0x1ac0]
  | 9, false => [0x930, 0x1130, 0x1930]
  | 9, true => [0x530, 0x1530]
  | 10, false => [0x5ec, 0x7ec]
  | 10, true => [0x2ec, 0x6ec]
  | 11, false => [0x13]
  | 11, true => [0x113]
  | _, _ => []

def extra (t : Nat) := width (t+1)+2-width t

def output (t v h : Nat) :=
  walk (v+2^width t*h) 1%2^width (t+1)

theorem bounds : ∀t : Fin 11,width t.val≤width (t.val+1)+2 ∧
    23≤2*(t.val+1)+width (t.val+1) := by decide +kernel

theorem checked : ∀t : Fin 11,∀b : Bool,
    (states t.val b).all (fun v =>
      (List.range (2^extra t.val)).all (fun h =>
        (states (t.val+1) b).contains (output t.val v h)))=true := by
  decide +kernel

def edge (m : Int) (t : Nat) := m-22+↑t+↑(width t)
def Front (y : Nat → Row) (m : Int) :=
  ∀t<11,∀i<edge m (t+1),y (t+1) i=step (y t) i

theorem ordinary (x : Row) (m : Int) : Front (run x) m :=
  fun _ _ _ _ => rfl

variable {m : Int} {y : Nat → Row}

theorem next {t v h : Nat} {b : Bool} (l : t<11)
    (u : v∈states t b) (r : h<2^extra t) :
    output t v h∈states (t+1) b := by
  have e := List.all_eq_true.mp (checked ⟨t,l⟩ b) v u
  exact List.contains_iff_mem.mp (List.all_eq_true.mp e h (List.mem_range.mpr r))

def window (y : Nat → Row) (m : Int) (t : Nat) :=
  word (y t) (m-22+↑t) (width t)

theorem Front.qualified (f : Front y m) (h : word (y 0) (m-22) 22=plate)
    (t : Nat) (l : t≤11) : window y m t∈states t (y 0 m) := by
  induction t with
  | zero =>
    rw [window,Int.natCast_zero,Int.add_zero,show width 0=22+1 from rfl,
      splitWord _ _ 22 1,h,show m-22+↑(22:Nat)=m by omega,
      show word (y 0) m 1=(y 0 m).toNat by simp [word]]
    cases y 0 m <;> decide +kernel
  | succ t ih =>
    have r := (bounds ⟨t,l⟩).1
    change width t≤width (t+1)+2 at r
    let a := m-22+↑t
    let u := word (y t) (a+↑(width t)) (extra t)
    have p := next (h:=u) (by omega : t<11) (ih (by omega)) (short ..)
    have e : window y m (t+1)=word (run (y t) 1) (a+↑(1:Nat)) (width (t+1)) := by
      rw [window,show m-22+↑(t+1:Nat)=a+↑(1:Nat) by unfold a;omega]
      exact same (fun i _ s => f t l i (by unfold edge a at *;omega))
    rw [e,move _ _ 1 (w:=width t+extra t) (by unfold extra;omega),
      splitWord _ _ (width t) (extra t)]
    exact p

private theorem single {v : Nat} {b : Bool} (e : v∈states 11 b) :
    v=19+256*b.toNat := by
  cases b
  · change v∈[19] at e
    exact List.mem_singleton.mp e
  change v∈[275] at e
  exact List.mem_singleton.mp e

theorem Front.packet (f : Front y m) (h : word (y 0) (m-22) 22=plate) :
    word (y 11) (m-11) 9=19+256*(y 0 m).toNat := by
  have g := f.qualified h 11 (by decide)
  rw [window,show m-22+↑(11:Nat)=m-11 by omega] at g
  exact single g

end Rule30.Cable.Ferry.Channel
