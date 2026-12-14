import Rule30.QuickLibraryBraidCap

/-!
Two fixed detectors at the end of a finite scan. A flash cannot
occur early in a transporting strip. At arrival a three-site stop
changes permanently, excluding every subsequent tick.
-/
namespace Rule30.Quick.Seven.Library.Braid.Cap
open Packet
open Pulse (Left)
open Carrier (flash dark)

def pattern (b : Bool) (i : Nat) :=
  if i≤363 then terminal (363-i) else (tag b).testBit (i-364)

def marker (b : Bool) : Detector where
  start := -363
  pattern := List.ofFn fun i : Fin 374 => pattern b i.val
  nonempty := by intro h;have := congrArg List.length h;rw [List.length_ofFn] at this;contradiction

variable {x : Row} {a b : Bool} {s : Tape} {n t : Nat}

set_option maxRecDepth 4000 in
theorem signal (x : Row) (b : Bool) :
    (marker b).fires x ↔ ∀ j : Nat, j<374 → x (-363+↑j)=pattern b j := by
  simp only [Detector.fires,marker,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  exact ⟨fun h j l => h ⟨j,l⟩,fun h j => h _ j.isLt⟩

theorem shines (h : (marker b).fires x) : flash x := by
  intro i lo hi
  have u := (signal x b).mp h (363+i).toNat (by omega)
  rw [pattern,if_pos (by omega),terminal,if_pos (by omega),
    show -363+↑(363+i).toNat=i by omega] at u
  exact u

theorem arrival (h : Left x 1 terminal) (g : Has x 1 10 (tag a)) :
    (marker a).fires x := by
  apply (signal _ _).mpr
  intro i hi
  rw [pattern]
  split
  · rw [show -363+(↑i:Int)=1-1-↑(363-i:Nat) by omega,h]
  rw [show -363+(↑i:Int)=1+↑(i-364:Nat) by omega]
  exact (g _ (by omega)).symm

theorem early (a : Bool) (s : Tape) (lt : t<time n) :
    ¬flash (run (seed a s n) t) := by
  intro f
  by_cases near : time n≤t+180
  · have u := dark f (time n-t) (by omega) (-180) (by omega) (by omega)
    rw [←run_add,show t+(time n-t)=time n by omega] at u
    have v := arrive a s n
    have z := shines (arrival v.1 v.2) (-180) (by decide) (by decide)
    exact Bool.noConfusion (u.symm.trans z)
  have u := dark f 12 (by decide) (-133) (by decide) (by decide)
  rw [←run_add,show (-133:Int)= -145+12 by decide] at u
  have v : run (seed a s n) (t+12) (-145+12)=run (seed a s n) t (-145) := by
    have loaded := program a s n
    by_cases first : t<11
    · exact loaded.strip.repeat (.inl rfl) (-145) t
        (by rw [bottom];unfold low;omega) (by unfold start;omega)
    let k := (t-11)/192
    have le : k<n := by unfold k;unfold time at near;omega
    have g := (loaded.scan (Nat.le_of_lt le)).1.strip
    have e := g.repeat (.inr rfl) (-145) (t-time k)
      (by unfold reader start foot time k; unfold time at near;omega)
      (by unfold reader start time k;omega)
    rw [←run_add,←run_add,show time k+(t-time k+12)=t+12 by unfold time k;omega,
      show time k+(t-time k)=t by unfold time k;omega] at e
    exact e
  exact Bool.noConfusion (u.symm.trans (v.trans (f (-145) (by decide) (by decide))))

private theorem border (h : Left x 1 terminal) (t : Nat) (i : Int) (le : i≤-364) :
    run x t i=decide (i%2=0) := by
  induction t generalizing i with
  | zero =>
    have a := h (-i).toNat
    rw [terminal,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      show (1:Int)-1-↑(-i).toNat=i by omega] at a
    exact a.trans (decide_eq_decide.mpr (by omega))
  | succ t ih =>
    rw [run,step,ih (i-1) (by omega),ih i le]
    by_cases a : i%2=0
    · simp [localRule,a,show (i-1)%2≠0 by omega]
    rw [ih (i+1) (by omega)]
    simp [localRule,a,show (i-1)%2=0 by omega,show (i+1)%2=0 by omega]

private theorem latch (h : Left x 1 terminal) (t : Nat) :
    run x (t+1) (-363)=false ∧ run x (t+1) (-362)=true := by
  induction t with
  | zero =>
    have u : x (-364)=true := h 364
    have a : x (-363)=true := h 363
    have b : x (-362)=false := h 362
    have c : x (-361)=false := h 361
    change localRule (x (-364)) (x (-363)) (x (-362))=false ∧
      localRule (x (-363)) (x (-362)) (x (-361))=true
    rw [u,a,b,c]
    exact ⟨rfl,rfl⟩
  | succ t ih =>
    let z := run x (t+1)
    have a : z (-364)=true := border h _ _ (by decide)
    change localRule (z (-364)) (z (-363)) (z (-362))=false ∧
      localRule (z (-363)) (z (-362)) (z (-361))=true
    change z (-363)=false ∧ z (-362)=true at ih
    rw [a,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem detection (a b : Bool) (s : Tape) (n t : Nat) :
    (marker b).fires (run (seed a s n) t) ↔ t=time n ∧ control a s n=b := by
  obtain ⟨left,tagged⟩ := arrive a s n
  constructor
  · intro h
    have eq : t=time n := by
      by_cases lt : t<time n
      · exact False.elim (early a s lt (shines h))
      by_cases gt : time n<t
      · have u : run (seed a s n) t (-363)=true := (signal _ _).mp h 0 (by decide)
        rw [show t=time n+(t-time n-1+1) by omega,run_add,(latch left _).1] at u
        contradiction
      omega
    subst t
    have e := (signal _ _).mp h 371 (by decide)
    rw [pattern,if_neg (by decide),tag_bits,if_pos (by decide)] at e
    have u : run (seed a s n) (time n) 8=(!b) := e
    have v := (address_bit tagged).symm.trans u
    exact ⟨rfl,Bool.not_inj v⟩
  rintro ⟨rfl,rfl⟩
  exact arrival left tagged

end Rule30.Quick.Seven.Library.Braid.Cap
