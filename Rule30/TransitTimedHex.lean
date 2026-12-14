import Rule30.TransitTimedDigits

/-!
The second sample on Ring is the fixed empty line, ray 2.
Its residue test distinguishes the terminator from every
nonempty suffix even when the low digit is twelve.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Timed.Hex
open Ring (body scale launch row)
open Pulse (Word)
open HeadPilot (q live)
open Shuttle (Counts half table)

theorem bit {s i a d : Nat}
    (e : s+1+d=scale i*(s/scale i+a)) (h : a%13=12) :
    readAt q (live (s+1)) (4*i) 2 d=true ↔ s/scale i%13=12 := by
  rw [readAt,Ring.advance,←Nat.add_assoc,e]
  change live (scale i*(s/scale i+a)+scale i*2) 2=true ↔ _
  rw [←Nat.mul_add,HeadPilot.zero,decide_eq_true_eq,Nat.mul_mod,Ring.rotating]
  have u : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rcases u with u|u|u <;> rw [u]
  · rw [show scale 0%13=1 by decide];omega
  · rw [show scale 1%13=3 by decide];omega
  rw [show scale 2%13=9 by decide];omega

def gate (x : Row) (i a : Nat) := watch q x (4*i) a 2 (fun _ => true)

theorem detects (j : Nat) (w : Word) (i a : Nat) (h : a%52=38) :
    gate (row j w) i a=true ↔ i=j+w.length := by
  rw [row,←index,gate,test]
  have v : a%13=12 := by omega
  constructor
  · rintro ⟨d,u,_,f,g⟩
    obtain ⟨e,k⟩ := (pulse (carrier _) u).mp f
    have l : j≤i := by
      by_cases b : j≤i
      · exact b
      have z := low (body w) (show 4*i<4*j by omega)
      unfold n at k
      omega
    exact (atEnd w l).mp ((bit (i:=i) e v).mp g)
  intro y
  subst i
  obtain ⟨d,u,e⟩ := present (n j w) (4*(j+w.length)) a (by omega)
  have k : n j w/2^(4*(j+w.length))=12 := tip j w
  refine ⟨d,u,rfl,(pulse (carrier _) u).mpr ⟨e,by omega⟩,?_⟩
  rw [bit (i:=j+w.length) e v,tip]

def offset (c : Nat) := 38+52*((c-320)/416)

def count (x : Row) (c : Counts) := if x 2 then 8*c.fresh else c.reverse

theorem timing (x : Row) {v : Word} (h : v≠[]) :
    let c := count x ⟨body v-12,half v⟩
    let a := offset c
    38≤a ∧ a%52=38 ∧ 8*(a+2)≤c ∧ c<8*16*(a-1) := by
  have z := Ring.large h
  have y := Ring.digits false v.head?
  dsimp only [count,offset,half,body]
  split <;> omega

def write (x : Row) (f : Option Counts) (t : Nat) :=
  match f with
  | none => decide (t=0)
  | some c => Queue.someUpTo t fun i =>
      decide (8*t=scale i*count x c) && gate x i (offset (count x c))

theorem matched (j : Nat) (w : Word) {v : Word} (h : v≠[]) (t : Nat) :
    write (row j w) (table v) t=true ↔
      8*t=scale (j+w.length)*count (row j w) ⟨body v-12,half v⟩ := by
  obtain ⟨a,r,hb,_⟩ := timing (row j w) h
  rw [table,if_neg h]
  simp only [write,Queue.anyBound,Bool.and_eq_true,decide_eq_true_eq,
    detects j w _ _ r]
  constructor
  · rintro ⟨i,_,z,rfl⟩
    exact z
  intro g
  have b : j+w.length<scale (j+w.length) := by
    have := Nat.lt_two_pow_self (n:=4*(j+w.length))
    unfold scale;omega
  have l := Nat.mul_le_mul_left (scale (j+w.length))
    (show 8≤count (row j w) ⟨body v-12,half v⟩ by omega)
  exact ⟨_,by omega,g,rfl⟩

theorem added (j : Nat) (w : Word) {v : Word} (h : v≠[]) (t : Nat) :
    8*t=scale (j+w.length)*count (row j w) ⟨body v-12,half v⟩ ↔
      launch j w+t=launch j (w++v) := by
  rw [count,Ring.empty]
  dsimp only
  by_cases z : w=[]
  · rw [z,List.isEmpty_nil,if_pos rfl,List.nil_append,List.length_nil,Nat.add_zero,
      Nat.mul_left_comm,Ring.tip,launch]
    have e : body v+1=13+(body v-12) := by have := Ring.large h;omega
    rw [e,Nat.mul_add _ 13];omega
  obtain ⟨u,b,rfl⟩ := Ring.final w z
  rw [if_neg (by simp),List.length_append,show [b].length=1 from rfl,
    ←Nat.add_assoc,Ring.stepScale,Nat.mul_assoc,Nat.mul_left_comm,
    List.append_assoc,List.cons_append,List.nil_append,←Shuttle.offset j u b h]
  omega

theorem equivalent (j : Nat) (w v : Word) (t : Nat) :
    write (row j w) (table v) t=true ↔ Ring.Write (row j w) (Ring.table v) t := by
  obtain ⟨u,f,e⟩ := Ring.append j w v
  have eq : write (row j w) (table v) t=true ↔ t=u := by
    by_cases h : v=[]
    · rw [h,List.append_nil] at e
      rw [h,table,if_pos rfl,write,decide_eq_true_eq]
      omega
    rw [matched j w h,added j w h]
    omega
  rw [eq]
  exact ⟨fun p => p.symm ▸ f,fun p => Ring.writeUnique p f⟩

end Rule30.Rotor.Front.Pair.Compass.Timed.Hex
