import Rule30.CompassDuetPair

/-!
Every high count can be installed at a comparison. For odd inputs,
one disabled width-three block translates the high parity.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)

def program (x : Nat) : Program := if x%2=0 then [] else [0]

theorem empty : upper [] 0=0 := by
  rw [upper,Radix.rank,if_pos (by simp)]

theorem padded : (upper [0] 0).testBit 0=true := by
  have z : Radix.rank 4 [] 0=0 := by rw [Radix.rank,if_pos (by simp)]
  have a : upper [0] 0=Radix.field 3 0 0 0 := by
    rw [upper,Radix.opened (by decide),Radix.top,Nat.zero_min,List.tail_cons,Nat.zero_div,z,
      Radix.block,Radix.ones,Nat.zero_mod,Nat.sub_zero]
    split <;> rfl
  rw [a,Radix.edge (by decide) (by decide),Radix.sign,Radix.cap]
  let f : Nat → Bool := fun _ => true
  have e := Radix.shift 3 f 0 0
  have g := Radix.low 3 f 0 (i:=2) (by decide)
  have h := Radix.low 3 f 0 (i:=1) (by decide)
  have v := Radix.low 3 f 0 (i:=0) (by decide)
  rw [Gray.bit,e,Nat.zero_testBit,Bool.xor_false] at g
  rw [Gray.bit,g] at h
  have u : (Radix.join 3 f 0).testBit 1=false :=
    (show ∀ a : Bool, (a ^^ true)=true → a=false by decide) _ h
  rw [Gray.bit,u,Bool.xor_false] at v
  exact v

theorem available (x : Nat) : (upper (program x) x).testBit 0=false := by
  let r := x/2
  by_cases h : x%2=0
  · rw [program,if_pos h,show x=0+2*r by unfold r;omega]
    exact Radix.recurring (p:=[]) (x:=0) (by change (upper [] 0).testBit 0=false;rw [empty];rfl) r
  rw [program,if_neg h,show x=1+2*r by unfold r;omega]
  have v : (upper [0] 1).testBit 0=false := by rw [reverse,padded];rfl
  exact Radix.recurring v r

theorem install (x r : Nat) :
    let p := program x
    let t := elapsed false p x (2*r)
    let v := x+2*r
    Rule30.run (row false p x) (t+14336) ((t:Int)+14318)=true ∧
      Rule30.run (row true p x) (t+14336) ((t:Int)+14318)=false ∧
      values (state false p x (2*r))=⟨v,0⟩ ∧ values (state true p x (4*r))=⟨v,0⟩ ∧
      values (state false p x (2*r+1))=⟨v+1,0⟩ ∧
      values (state true p x (4*r+1))=⟨v,1⟩ := by
  obtain ⟨_,_,_,_,a,b⟩ := together (available x) r
  obtain ⟨u,v,w,t,_⟩ := outcomes (available x) r
  exact ⟨a,b,u,v,w,t⟩

end Rule30.Rotor.Front.Pair.Compass.Duet
