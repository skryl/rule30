import Rule30.WatchHeadCascadeShield

/-!
Two timing classes use the same writer. A packet precedes a blank
interval and a single data bit. Nothing farther right is prescribed.
The next gate always sees the complement of this bit at offset 17.
-/
namespace Rule30.HeadCascade
open HeadCompare (near)
open Packet (Has evolve agree)
open Plan.Packed (join)

def base (second : Bool) : Nat := if second then 22 else 981
def flight (second : Bool) (n : Nat) := base second+2048*n
def block (second x : Bool) : Nat :=
  if second then 0x202c1+x.toNat else 0x38301+2*x.toNat

theorem duration (s : Bool) (n : Nat) : 22≤flight s n := by
  cases s <;> simp [flight,base] <;> omega

structure Flight (v : Row) (j : Int) (s : Bool) (n : Nat) (x : Bool) : Prop where
  start : Has v j 18 (block s x)
  blank : ∀ i, j+17<i → i<j+17+2*↑(flight s n) → v i=false

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
private theorem fixed : ∀ s x : Bool, evolve (block s x) 2048=block s x ∧
    agree 17 (evolve (block s x) (base s)) (near x false true)=true := by
  decide +kernel

theorem short (s x : Bool) {i : Nat} (h : 18≤i) : (block s x).testBit i=false := by
  have w : ∀ s x : Bool, block s x<2^18 := by decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (w s x)
    (Nat.pow_le_pow_right (by decide) h))

namespace Flight
variable {v : Row} {j : Int} {s : Bool} {n : Nat} {x : Bool}

theorem head (h : Flight v j s n x) : v (j+17)=true := by
  have p : ∀ s x : Bool, (block s x).testBit 17=true := by decide +kernel
  exact (h.start 17 (by decide)).symm.trans (p s x)

theorem channel (h : Flight v j s n x) :
    Has v j (17+2*flight s n) (block s x) := by
  intro i hi
  by_cases d : i<18
  · exact h.start _ d
  rw [h.blank _ (by omega) (by omega),short _ _ (by omega)]

private theorem advance (h : Flight v j s (n+1) x) :
    Flight (run v 2048) (j+2048) s n x := by
  have f : flight s (n+1)=2048+flight s n := by simp only [flight,Nat.mul_succ];omega
  have p := duration s n
  constructor
  · have w := h.channel.after 2048 (m:=18) (by omega)
    rw [(fixed s x).1] at w
    exact w
  intro i l g
  exact HeadCompare.blank _ _ _ (fun k a b => h.blank _ (by omega) (by omega))

theorem packet (h : Flight v j s n x) :
    Has (run v (flight s n)) (j+↑(flight s n)) 17 (near x false true) := by
  induction n generalizing v j with
  | zero =>
    have p := h.channel.after (base s) (m:=17) (by simp [flight])
    rw [show flight s 0=base s by simp [flight]]
    exact p.replace (Nat.le_refl _) (fixed s x).2
  | succ n ih =>
    have f : flight s (n+1)=2048+flight s n := by simp only [flight,Nat.mul_succ];omega
    rw [f,run_add,show j+↑(2048+flight s n:Nat)=j+2048+↑(flight s n) by omega]
    exact ih h.advance

theorem arrive (h : Flight v j s n x) {p : Bool}
    (endbit : v (j+17+2*↑(flight s n))=p) :
    Gate (run v (flight s n)) (j+↑(flight s n)) x p := by
  have d := duration s n
  have a := HeadBoundary.clear (t:=flight s n) (j:=j+17) (x:=v) (by omega) h.blank
  rw [h.head,endbit] at a
  apply Has.append h.packet (m:=1) (b:=(!p).toNat)
  intro i hi
  rw [show i=0 by omega,show j+↑(flight s n)+↑(17:Nat)+↑(0:Nat)=j+17+↑(flight s n) by omega,a]
  cases p <;> rfl

theorem first (h : Flight v j s n x) {p : Bool} (endbit : v (j+17+2*↑(flight s n))=p) :
    let t := flight s n
    let k := j+17+↑t
    (∀ m<t-1, ∀ i, k-1≤i → i≤k+1 → run v m i=false) ∧
    run v (t-1) (k-1)=true ∧ run v (t-1) k=false ∧ run v (t-1) (k+1)=p := by
  have d := duration s n
  have left := HeadBoundary.clear (j:=j+17) (t:=flight s n-1) (x:=v) (by omega)
    (fun i lo hi => h.blank i lo (by omega))
  rw [h.head,h.blank _ (by omega) (by omega)] at left
  have right := HeadBoundary.clear (j:=j+17+2) (t:=flight s n-1) (x:=v) (by omega)
    (fun i lo hi => h.blank i (by omega) (by omega))
  rw [h.blank (j+17+2) (by omega) (by omega),
    show j+17+2+2*↑(flight s n-1:Nat)=j+17+2*↑(flight s n) by omega,endbit] at right
  dsimp only
  refine ⟨fun m hm i l g => HeadCompare.blank _ _ _
      (fun k u w => h.blank k (by omega) (by omega)),
    ?_,HeadCompare.blank _ _ _ (fun k u w => h.blank k (by omega) (by omega)),?_⟩
  · rwa [show j+17+↑(flight s n)-1=j+17+↑(flight s n-1:Nat) by omega]
  rw [show j+17+↑(flight s n)+1=j+17+2+↑(flight s n-1:Nat) by omega,right]
  simp

end Flight
end Rule30.HeadCascade
