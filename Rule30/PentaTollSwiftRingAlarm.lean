import Rule30.PentaTollSwiftRingEntry

/-! All-time spatial and vertical plate readings including startup.
Every input produces two hits per eight turns. The shorter interval
has length one turn for unequal bits and two turns for equal bits. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def bell (k : Nat) := 344+anchor k
def first (a b : Bool) : Nat := if a then (if b then 3 else 7) else (if b then 1 else 4)
def gap (a b : Bool) : Nat := if a=b then 2 else 1
def hits (a b : Bool) (k : Nat) :=
  k%8=first a b ∨ k%8=(first a b+gap a b)%8

theorem scheduled (a b : Bool) (k : Nat) : states a b (k+1)=2 ↔ hits a b k := by
  rw [states,packet,chart]
  have l := Nat.mod_lt k (show 0<8 by decide)
  unfold assign hits
  rw [show (k+1)%8=(k%8+1)%8 by omega]
  generalize k%8=m at l ⊢
  rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide

theorem two (a b : Bool) :
    first a b<8 ∧ (first a b+gap a b)%8<8 ∧ first a b≠(first a b+gap a b)%8 := by
  cases a <;> cases b <;> decide

theorem spacing (a b : Bool) (k d : Nat) (l : 0<d) (s : d≤2) :
    hits a b k ∧ hits a b (k+d) ↔ d=gap a b ∧ k%8=first a b := by
  cases a <;> cases b <;> simp [hits,first,gap] <;> omega

variable {x : Row} {a b : Bool} {t : Nat}

theorem early (h : Ready (run x 344) a b) (l : t<344) (e : sparse (run x) t) : False := by
  let d := bell 0-t
  have q : t+d=bell 0 := by unfold d bell anchor;omega
  let j : Fin 31 := ⟨(d-101)/570,by unfold bell anchor at q;omega⟩
  have r : j.val=(d-101)/570 := rfl
  have u := (highs j).1
  let z := 965+probe j-d
  have o : 325≤z ∧ z≤905 := by unfold z probe;unfold bell anchor at q;omega
  have p := (Toll.Ready.screen h (carries a b)).blank 0 o.1 o.2
  rw [←run_add,show 344+(depart 0+z)=t+probe j by
    unfold bell anchor at q;unfold depart z;omega,e.2] at p
  contradiction

theorem later (x : Row) (n : Nat) :
    sparse (run x) (344+n) ↔ sparse (run (run x 344)) n := by
  simp only [sparse,Nat.add_assoc,run_add x 344]

namespace Input
variable (h : Input x a b)
include h

theorem taps (t : Nat) :
    sparse (run x) t ↔ ∃k,t=bell k ∧ hits a b k := by
  by_cases l : t<344
  · refine iff_of_false (early h.reached l) ?_
    rintro ⟨k,e,_⟩
    unfold bell at e;omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [later,(Toll.Ready.screen h.reached (carries a b)).taps]
  simp [bell,scheduled]

theorem plateAt (t : Nat) : plate.fires (run x t) ↔ sparse (run x) t := by
  constructor
  · intro e
    exact (Toll.follows (m:=run x) e (fun _ _ => run_add ..)).sparse
  intro e
  obtain ⟨k,rfl,z⟩ := (h.taps t).mp e
  rw [bell,run_add]
  exact (Toll.Ready.spatial h.reached (carries a b) _).mpr ⟨k,rfl,(scheduled _ _ _).mpr z⟩

theorem raw (k : Nat) :
    run x (bell k+326) (-5590)=false ↔ hits a b k := by
  have z := Toll.Ready.pulse h.reached (carries a b) k
  rw [show bell k+326=344+Toll.mark k by unfold bell anchor Toll.mark;omega,
    run_add,z,decide_eq_false_iff_not,Decidable.not_not,scheduled]

theorem intervals (t d : Nat) (l : 0<d) (s : d≤2) :
    sparse (run x) t ∧ sparse (run x) (t+period*d) ↔
      d=gap a b ∧ ∃k,t=bell k ∧ k%8=first a b := by
  have add (k : Nat) : bell k+period*d=bell (k+d) := by
    unfold bell anchor;rw [Nat.mul_add];omega
  rw [h.taps,h.taps]
  constructor
  · rintro ⟨⟨k,rfl,u⟩,i,e,v⟩
    rw [add] at e
    have f : i=k+d := by unfold bell anchor period at e;omega
    rw [f] at v
    obtain ⟨r,g⟩ := (spacing a b k d l s).mp ⟨u,v⟩
    exact ⟨r,k,rfl,g⟩
  rintro ⟨r,k,rfl,g⟩
  obtain ⟨u,v⟩ := (spacing a b k d l s).mpr ⟨r,g⟩
  exact ⟨⟨k,rfl,u⟩,k+d,add k,v⟩

end Input
end Rule30.Penta.Toll.Swift.Ring
