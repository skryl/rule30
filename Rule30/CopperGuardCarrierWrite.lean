import Rule30.CopperGuardCarrierRead

/-!
At every twelfth tick a single cell holds each flag. The equality
below compares two unedited evolutions at the same time. No edits
are used in the alarm theorem.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Ruler (frame)

def store (f : Stream) (n : Int) (a : Bool) : Stream :=
  fun k => if k=n then (a,(f k).2) else f k

theorem literal : ∀ a b c : Bool, ∀ k : Fin 48,
    bit (a,b) 0 k.val=(if k.val=0 then a else bit (c,b) 0 k.val) := by
  decide +kernel

theorem change (f : Stream) (n : Int) (a : Bool) (i : Int) :
    sheet (store f n a) 0 i=if i= -48*n then a else sheet f 0 i := by
  simp only [sheet,Nat.zero_mod,store]
  by_cases h : -i/48=n
  · rw [if_pos h,literal a _ (f (-i/48)).1 ⟨(-i%48).toNat,by omega⟩]
    simp only [show (-i%48).toNat=0 ↔ i= -48*n by omega]
  rw [if_neg h,if_neg (by omega)]

theorem cell (f : Stream) (n i : Int) (a : Bool) (t : Nat) (h : t%12=0) :
    run (sheet (store f n a) 0) t i=
      if i=↑t-48*n then a else run (sheet f 0) t i := by
  have e (x : Row) : run x t i=frame x t (i-↑t) := by rw [frame,Int.sub_add_cancel]
  have g (u : Stream) : sheet u t=sheet u 0 := by funext j;simp [sheet,h]
  rw [e,e (sheet f 0),idle,idle,g,g,change]
  simp only [show i-↑t= -48*n ↔ i=↑t-48*n by omega]

theorem flagCell (f : Stream) (n : Int) (t : Nat) (h : t%12=0) :
    run (sheet f 0) t (↑t-48*n)=(f n).1 := by
  have a : store f n (f n).1=f := by
    funext k
    by_cases g : k=n <;> simp [store,g]
  have e := cell f n (↑t-48*n) (f n).1 t h
  rwa [a,if_pos rfl] at e

theorem joined (f : Stream) (n : Int) (a : Bool) (t : Nat) (h : t%12=0) :
    let x := run (sheet f 0) t
    let z : Row := fun i => if i=↑t-48*n then a else x i
    ∀ k, run z k=run (sheet (store f n a) 0) (t+k) := by
  intro x z k
  have e : z=run (sheet (store f n a) 0) t := by funext i;exact (cell f n i a t h).symm
  rw [e,run_add]

theorem latest (f : Stream) (n t : Nat) (a : Bool) (h : t%12=0) :
    let x := run (sheet f 0) t
    let z : Row := fun i => if i=↑t-48*(n:Int) then a else x i
    ∀ k, report (fun i => run z (k+i) 0)=true ↔
      ∃ m : Nat, t+k=48*m+9 ∧ (if m=n then a else (f m).1)=true := by
  intro x z k
  have e : (fun i => run z (k+i) 0)=
      (fun i => run (sheet (store f n a) 0) (t+k+i) 0) := by
    funext i
    rw [Nat.add_assoc,←joined f n a t h]
  rw [e,zero]
  apply exists_congr
  intro m
  by_cases b : m=n
  · simp [store,b]
  simp [store,b,show (↑m:Int)≠ ↑n by omega]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
