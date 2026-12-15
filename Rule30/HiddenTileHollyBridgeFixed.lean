import Rule30.HiddenTileHollySerialCone

/-! A common pair of backgrounds for every input and every finite
number of extra feedback turns. Both all-time detector results are
exact. A final release replaces the endless cyclic controller. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge.Fixed
open Ivy.Fifo (Word)
open Serial (west east reach)
open Queue (input)

def pull : Word → Word
  | d::_::_::w => d::pull w
  | _ => []
def blocks (w : Word) := pull (w.drop 2)
def n (ds : Word) (r : Nat) := drain ds+4+r
def reader (w : Word) := feed (blocks w)
def init (w : Word) := input (pins (w[0]?.getD false) (w[1]?.getD false))
def limit (r : Nat) (w : Word) := n (blocks w) r
def install (r : Nat) := Serial.install reader (limit r) init
def board (a b : Bool) (ds : Word) (r : Nat) := (install r).row (seed a b ds)
def forever (a b : Bool) (ds : Word) := Direct.row (feed ds) (input (pins a b))

variable {a b c d : Bool} {ds : Word} {r k t : Nat} {i : Int}

theorem parsed (a b : Bool) (ds : Word) : blocks (seed a b ds)=ds := by
  change pull (older ds)=ds
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [older,pull,ih]

theorem count (a b : Bool) (ds : Word) (r : Nat) :
    limit r (seed a b ds)=n ds r := by rw [limit,parsed]

theorem size (a b : Bool) (ds : Word) (r : Nat) :
    ((install r).data (seed a b ds)).length≤12482+709278*(n ds r) := by
  rw [←count a b]
  exact Serial.install.size _ _ _ _

theorem actual (a b : Bool) (ds : Word) (r : Nat) :
    board a b ds r=Serial.row (feed ds) (n ds r) (input (pins a b)) := by
  rw [board,install,Serial.install.row,reader,parsed,count]
  rfl

theorem ready (a b : Bool) (ds : Word) (r : Nat) :
    Serial.Pins (board a b ds r) (feed ds) (n ds r) (input (pins a b)) := by
  rw [actual]
  exact Serial.mounted _ _ _

theorem common (a b c d : Bool) (ds : Word) (r : Nat) (i : Int) :
    board a b ds r i≠board c d ds r i ↔ (i=73 ∧ a≠c) ∨ (i=78 ∧ b≠d) := by
  rw [actual,actual,Serial.row,Serial.row]
  by_cases h : i<72
  · simp [h,show i≠73 by omega,show i≠78 by omega]
  rw [if_neg h,if_neg h]
  by_cases u : i<84
  · have chk : ∀a b c d : Bool,∀j : Fin 12,
        (Direct.raw (input (pins a b))).testBit j.val≠(Direct.raw (input (pins c d))).testBit j.val ↔
        (j.val=1 ∧ a≠c) ∨ (j.val=6 ∧ b≠d) := by decide +kernel
    have v := chk a b c d ⟨(i-72).toNat,by omega⟩
    dsimp only at v
    rw [v]
    simp only [show (i-72).toNat=1 ↔ i=73 by omega,show (i-72).toNat=6 ↔ i=78 by omega]
  have z (a b : Bool) : (Direct.raw (input (pins a b))).testBit (i-72).toNat=false := by
    have p := Serial.row.east (feed ds) (n ds r) (input (pins a b)) (show 84≤i by omega)
    rwa [Serial.row,if_neg h] at p
  simp [z,show i≠73 by omega,show i≠78 by omega]

theorem cone (a b : Bool) (l : reach (n ds r)≤i-↑t) :
    run (board a b ds r) t i=run (forever a b ds) t i := by
  rw [actual]
  exact Serial.sameCone _ _ _ l

theorem slotAt (a b : Bool) (l : k<n ds r) :
    At (run (board a b ds r) 156) a b ds k := by
  have v := (ready a b ds r).after
  let f := feed ds
  let m := n ds r-k-1
  have q : n ds r=k+(m+1) := by unfold m;omega
  rw [q,Serial.segment.join] at v
  have h := v.split
  rw [Serial.segment.length,Serial.segment.eval,Nat.zero_add,Serial.segment] at h
  exact ⟨_,h⟩

theorem spatial (a b : Bool) (ds : Word) (r t : Nat) :
    detector.fires (run (board a b ds r) t) ↔
      ∃k,k≤n ds r ∧ t=Direct.date k ∧ source a b ds k=[] := by
  rw [(ready a b ds r).spatial]
  apply exists_congr
  intro k
  rw [←marked]
  rfl

theorem vertical (a b : Bool) (ds : Word) (r t : Nat) :
    found (board a b ds r) t ↔ detector.fires (run (board a b ds r) t) := by
  rw [(ready a b ds r).vertical,(ready a b ds r).spatial]

theorem ended (a b : Bool) (ds : Word) (r : Nat) :
    source a b ds (n ds r)=[] ↔ ¬(a=true ∧ b=true) := by
  rw [n,Nat.add_assoc,empty]
  cases a <;> cases b <;> simp [stops] <;> omega

theorem final (a b : Bool) (ds : Word) (r t : Nat) :
    Serial.finalDetector.fires (run (board a b ds r) t) ↔
      t=Direct.date (n ds r) ∧ ¬(a=true ∧ b=true) := by
  rw [(ready a b ds r).finalSpatial,←ended a b ds r,←marked]
  rfl

theorem sourceOutcome (a b : Bool) (ds : Word) :
    Halts CTS.next CTS.halted (CTS.initial program (seed a b ds)) ↔ ¬(a=true ∧ b=true) := by
  have g : Loaded (forever a b ds) a b ds := Direct.mounted _ _
  exact g.halts.trans g.result

theorem fixed (r : Nat) :
    ∃e : Encoding,e.left=west ∧ e.right=east ∧ ∀a b ds,
      let w := seed a b ds
      let z := e.row w
      (e.data w).length≤12482+709278*(n ds r) ∧
      (Halts CTS.next CTS.halted (CTS.initial program w) ↔ detector.eventually z) ∧
      (∀k,k<n ds r → read (run z 156) ds k=(source a b ds k).head?.getD false) ∧
      ∀t,Serial.finalDetector.fires (run z t) ↔
        t=Direct.date (n ds r) ∧ Halts CTS.next CTS.halted (CTS.initial program w) := by
  refine ⟨install r,rfl,rfl,fun a b ds =>
    ⟨size a b ds r,?_,fun _ l => (slotAt a b l).head,fun t => ?_⟩⟩
  · constructor
    · intro q
      exact ⟨_,(spatial a b ds r _).mpr ⟨_,Nat.le_refl _,rfl,
        (ended a b ds r).mpr ((sourceOutcome a b ds).mp q)⟩⟩
    rintro ⟨t,q⟩
    obtain ⟨k,_,_,h⟩ := (spatial a b ds r t).mp q
    exact ⟨k,h⟩
  rw [sourceOutcome]
  exact final a b ds r t

end Rule30.HiddenTile.Holly.Home.Bridge.Fixed
