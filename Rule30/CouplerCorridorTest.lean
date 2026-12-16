import Rule30.CouplerCorridorFresh

/-! Reachable windows after the growing profile. Keep 32 sites
through the branch point. An arbitrary fresh eastern neighbor
is allowed at every tick. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

def start := (bit 34).toNat+2*(bit 35).toNat+4*(bit 36).toNat

def input (b : Bool) :=
  start+8*(Key.label 2+2^17*(6+128*b.toNat))

def wide (b : Bool) (t : Nat) := if b then 32 else 32-(t-14)
def ph (t : Nat) : Int := 34+39*↑t
def driver (t : Nat) (v : Nat) := driven v (bit (ph t-1))

def options (b : Bool) (t z : Nat) : List Nat :=
  let w := wide b (t+1)
  let r := driver t z%2^w
  if w=wide b t then [r,driver t (z+2^w)%2^w] else [r]

def distinct : List Nat → List Nat
  | [] => []
  | i::u => if i∈u then distinct u else i::distinct u

theorem member (v : Nat) (u : List Nat) : v∈distinct u ↔ v∈u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun p => p.elim (fun e => e.symm ▸ h) id⟩
    rw [List.mem_cons,ih,List.mem_cons]

def chart (b : Bool) : Nat → List Nat
  | 0 => [input b]
  | t+1 => distinct ((chart b t).flatMap (options b t))

def clean (b : Bool) (m : Nat) :=
  (List.range m).all (fun t => (chart b t).all (fun z => z.testBit 0==bit (ph t)))

def Ready (x : Row) (a : Int) (b : Bool) :=
  Base x a 34 ∧ word x a 32=input b

def Tracks (x : Row) (a : Int) (b : Bool) (t : Nat) :=
  Base (run x t) a (ph t) ∧ word (run x t) a (wide b t)∈chart b t

theorem Ready.tracks (h : Ready x a b) (c : clean b m=true) (l : t≤m)
    (w : m≤35) : Tracks x a b t := by
  induction t with
  | zero =>
    have z : wide b 0=32 := by cases b <;> rfl
    refine ⟨h.1,?_⟩
    rw [run,z,h.2,chart]
    exact List.mem_singleton_self _
  | succ t ih =>
    obtain ⟨v,r⟩ := ih (by omega)
    have p : 0<wide b t := by unfold wide;split <;> omega
    have g := List.all_eq_true.mp (List.all_eq_true.mp c t
      (List.mem_range.mpr (by omega))) _ r
    rw [beq_iff_eq,word_bit _ _ p,Int.natCast_zero,Int.add_zero] at g
    have u := v.next (d:=false) (Or.inr (Or.inr g))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show ph t+39=ph (t+1) by unfold ph;omega] at u
    refine ⟨u,?_⟩
    rw [chart,member,List.mem_flatMap]
    refine ⟨_,r,?_⟩
    let k := wide b (t+1)
    let y := run x t
    change Base y a (ph t) at v
    have q := word_next y (a-1) k
    rw [Int.sub_add_cancel,v _ (by omega),show ph t+(a-1-a)=ph t-1 by omega] at q
    change word (Rule30.step y) a k∈_
    rw [q,options]
    dsimp only [driver]
    split
    · rename_i f
      change k=wide b t at f
      have d := crop y a k
      have e := short y a (k+1)
      have s : word y a (k+1)=word y a k ∨
          word y a (k+1)=word y a k+2^k := by
        rw [Nat.pow_succ] at e
        have v := Nat.mod_add_div (word y a (k+1)) (2^k)
        have b : word y a (k+1)/2^k<2 := by
          apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
          omega
        rcases (show ∀ i:Nat,i<2 → i=0 ∨ i=1 by omega) _ b with z|z <;>
          rw [z,d] at v <;> simp at v <;> omega
      rw [←f]
      rcases s with z|z
      · rw [z];exact List.mem_cons_self
      rw [z];exact List.mem_cons_of_mem _ (List.mem_cons_self)
    · rename_i f
      have e : k+1=wide b t := by
        unfold k wide at *
        cases b <;> simp at * <;> omega
      rw [e];exact List.mem_singleton_self _

end Rule30.Coupler.Corridor.Terminal
