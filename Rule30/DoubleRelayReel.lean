import Rule30.RoutingTape
import Rule30.RecurrentWrite

/-!
An eighth input cell reveals a ninth output cell on a seven-cell
Rule 110 scan. A preceding store supplies exactly the needed guard.
All unspecified eastern continuations are allowed.
-/
namespace Rule30.DoubleRelay.Reel
open Packet Routing Routing.Op
open Plan.Packed (join pack_bit pack_lt)
set_option Elab.async false

def rule (a b c : Bool) := (110:Nat).testBit (4*a.toNat+2*b.toNat+c.toNat)
def field (a b c : Bool) := 64*a.toNat+8*b.toNat+c.toNat
def cell (x : Row) (a b c : Bool) := Has x 0 7 (field a b c)
def scan (s : Bool) : Op := ⟨15,24,if s then 7234848 else 7234849,12⟩
def store (s : Bool) : Op := ⟨15,24,if s then 8124575 else 8124574,12⟩
def tag (a b c : Bool) := (!c) || (b && !a)
def needed (x : Row) (a b c : Bool) := a=false → b=true → c=true → x 7=true
def read (x : Row) := if x (-6) then (!x (-3)) || x (-1) else x (-3)

def Check (n v t k w m : Nat) :=
  ∀ r : Fin (2^m), agree k (evolve (join 1 n v r.val) t) w=true

variable {x y : Row} {i : Int} {n v t k w m : Nat} {s a b c : Bool}

theorem more (h : Has x i n v) (m : Nat) :
    ∃ r : Fin (2^m), Has x i (n+m) (join 1 n v r.val) := by
  let p (j : Nat) := x (i+n+j)
  refine ⟨⟨_,pack_lt p m⟩,h.append ?_⟩
  intro j hj
  simp [p,pack_bit,hj]

theorem checked (h : Has x i n v) (u : Check n v t k w m) (l : k+2*t≤n+m) :
    Has (run x t) (i+t) k w := by
  obtain ⟨r,g⟩ := more h m
  exact (g.after t l).replace (Nat.le_refl _) (u r)

theorem scanSafe (s : Bool) : (scan s).Safe := by cases s <;> constructor <;> decide +kernel
theorem storeSafe (s : Bool) : (store s).Safe := by cases s <;> constructor <;> decide +kernel

private def full (q : Op) (a b c : Bool) := join 1 24 q.bits (field a b c)
private theorem word {q : Op} (l : q.width=24) (h : q.Present x) (d : cell x a b c) :
    Has x (-24) 31 (full q a b c) := by
  rw [Present,l] at h
  exact h.append d

private theorem highCheck (s a b c : Bool) :
    ∀ r : Fin 16, (evolve (join 1 31 (full (scan s) a b c) r.val) 11).testBit 12=rule a b c :=
  by decide +revert +kernel

theorem emitted (h : (scan s).Present x) (d : cell x a b c) :
    run x 11 (-1)=rule a b c := by
  obtain ⟨r,g⟩ := more (word rfl h d) 4
  exact ((g.after (m:=13) 11 (by decide)) 12 (by decide)).symm.trans (highCheck s a b c r)

set_option maxHeartbeats 9000000 in
private theorem scanCheck (s a b c : Bool) :
    Check 31 (full (scan s) a b c) 15 8 (field b c s) 7 := by
  unfold Check;decide +revert +kernel

set_option maxHeartbeats 9000000 in
private theorem storeCheck (s a b c : Bool) :
    Check 31 (full (store s) a b c) 15 8
      (field (rule a b c) c s+128*(!rule a b c).toNat) 7 := by
  unfold Check;decide +revert +kernel

theorem scanned (h : (scan s).Present x) (d : cell x a b c) :
    Has (run x 15) (-9) 8 (field b c s) :=
  checked (word rfl h d) (scanCheck _ _ _ _) (by decide)

theorem stored (h : (store s).Present x) (d : cell x a b c) :
    Has (run x 15) (-9) 8 (field (rule a b c) c s+128*(!rule a b c).toNat) :=
  checked (word rfl h d) (storeCheck _ _ _ _) (by decide)

set_option maxHeartbeats 15000000 in
private theorem ninthCheck (s a b c : Bool) :
    ∀ r : Fin 256, (a=false → b=true → c=true → r.val.testBit 0=true) →
      (evolve (join 1 31 (full (scan s) a b c) r.val) 15).testBit 8=tag a b c := by
  decide +revert +kernel

theorem ninth (h : (scan s).Present x) (d : cell x a b c) (g : needed x a b c) :
    run x 15 (-1)=tag a b c := by
  obtain ⟨r,u⟩ := more (word rfl h d) 8
  have p : r.val.testBit 0=x 7 := u.split.2 0 (by decide)
  exact ((u.after (m:=9) 15 (by decide)) 8 (by decide)).symm.trans
    (ninthCheck _ _ _ _ r (fun l m n => p.trans (g l m n)))

theorem recovered (h : (scan s).Present x) (d : cell x a b c) (g : needed x a b c) :
    read (run x 15)=run x 11 (-1) := by
  have l := scanned h d
  have u (b c s : Bool) :
      (field b c s).testBit 3=c ∧ (field b c s).testBit 6=b := by decide +revert +kernel
  have v (a b c : Bool) : (if c then (!b) || tag a b c else b)=rule a b c :=
    by decide +revert +kernel
  rw [read,emitted h d,ninth h d g,
    show run x 15 (-6)=c from (l 3 (by decide)).symm.trans (u _ _ _).1,
    show run x 15 (-3)=b from (l 6 (by decide)).symm.trans (u _ _ _).2,v]

theorem ready (h : (store s).Present x) (d : cell x a b c) :
    let y := (store s).turn x
    let v := rule a b c
    cell y v c s ∧ y 7=(!v) ∧ needed y v c s := by
  have u := stored h d
  have t (z c s : Bool) : agree 7 (field z c s+128*(!z).toNat) (field z c s)=true ∧
      (field z c s+128*(!z).toNat).testBit 7=(!z) := by decide +revert +kernel
  have l := (u 7 (by decide)).symm.trans (t _ _ _).2
  refine ⟨?_,l,fun v _ _ => ?_⟩
  · intro i hi
    rw [u.replace (by decide : 7≤8) (t _ _ _).1 i hi,turn]
    congr 1
    dsimp [store]
    omega
  · rw [show (store s).turn x 7=(!rule a b c) from l,v];rfl

end Rule30.DoubleRelay.Reel
