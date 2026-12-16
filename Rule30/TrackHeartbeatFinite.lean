import Rule30.TrackHeartbeatStrip

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A known period on two columns bounds the search for any
event at or west of the eastern one. Arbitrary transients before T
and different periodic patterns on either side are allowed. -/

open Center.Reverse (word short)
open Center (word_bit)

def width (a b : Int) := (b-a-1).toNat
def limit (a b : Int) (p T : Nat) := T+p*2^width a b

variable {x : Row} {p T : Nat} {a b : Int}

theorem loop (l : a<b) (h : 0<p) (u : Beat x a p T) (v : Beat x b p T) :
    ∃s t,s<t ∧ t≤limit a b p T ∧ ∀i,i≤b → Match x s t i := by
  let w := width a b
  let f := fun j => word (run x (T+p*j)) (a+1) w
  obtain ⟨i,j,z,k,e⟩ := Cascade.duplicate (2^w) f (fun n => short ..)
  refine ⟨T+p*i,T+p*j,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left z h) _,
    Nat.add_le_add_left (Nat.mul_le_mul_left p k) _,?_⟩
  apply half l
  apply between (u.lock i j) (v.lock i j)
  intro r d g
  let n := (r-(a+1)).toNat
  have q : n<w := by unfold n w width;omega
  have t := congrArg (fun m : Nat => m.testBit n) e
  simp only [f,word_bit _ _ q] at t
  rwa [show a+1+↑n=r by unfold n;omega] at t

def Uses (test : Row → Bool) (b : Int) :=
  ∀ y z : Row, (∀t i,i≤b → run y t i=run z t i) → test y=test z

def scan (test : Row → Bool) (x : Row) (n : Nat) :=
  (List.range n).any fun t => test (run x t)

def Occurs (test : Row → Bool) (x : Row) := ∃t,test (run x t)=true

theorem finite {test : Row → Bool} (g : Uses test b)
    (l : a<b) (h : 0<p) (u : Beat x a p T) (v : Beat x b p T) :
    scan test x (limit a b p T)=true ↔ Occurs test x := by
  rw [scan,List.any_eq_true]
  constructor
  · rintro ⟨i,_,r⟩
    exact ⟨i,r⟩
  obtain ⟨s,t,m,n,f⟩ := loop l h u v
  rintro ⟨k,z⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases d : k<t
    · exact ⟨k,List.mem_range.mpr (by omega),z⟩
    let j := k-t
    apply ih (s+j) (by unfold j;omega)
    rw [←show t+j=k by unfold j;omega] at z
    refine (g _ _ ?_).trans z
    intro r i e
    rw [←run_add,←run_add,Nat.add_assoc,Nat.add_assoc t]
    exact f i e _

end Rule30.TrackHeartbeat
