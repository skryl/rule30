import Rule30.CompassBellApertureSevenFlareStation

/-!
The two original scanner tapes have exactly the same length.
A single one-hot token moves its one from one position to another.
No repeated copies of the input flag appear in the initial line.
-/
namespace Rule30.Watched.Control.Seven.Edge.Flare
open Well (Time Token Tape cells scanner)
open Scan (binary)
open Quay (line)

def headToken (b : Bool) := Token.dc (Quay.phase 0) (binary b true) (binary b true)

theorem flags (m : Nat) (b : Bool) (t r : Nat) (p : Well.Past) (x i : Nat)
    (u : i<Fuse.due m) :
    line (track m b) r p t x (r+i)=binary (b && decide (i≤t)) true := by
  rw [Quay.atMask _ _ _ _ _ _ u,Quay.flag]
  simp only [track]
  simp only [show Fuse.due m≤t+(Fuse.due m-i) ↔ i≤t by omega]

theorem initialTail (m : Nat) (b : Bool) {i : Nat} (l : 0<i) :
    line (track m b) 0 (fun _ => false) 0 Fuse.east i=
    line (track m false) 0 (fun _ => false) 0 Fuse.east i := by
  have h : 0<Fuse.due m := by unfold Fuse.due;omega
  by_cases u : i<Fuse.due m
  · rw [←Nat.zero_add i,flags _ _ _ _ _ _ i u,flags _ _ _ _ _ _ i u,
      decide_eq_false (show ¬i≤0 by omega)]
    simp
  simp only [line,track,Nat.zero_add,if_neg u,Nat.not_lt_zero,Bool.false_eq_true,
    show ¬Fuse.due m≤0 by omega,and_false,if_false]

theorem sourceSplit (m : Nat) : ∃ a z : Tape,∀ b,
    Quay.launch (track m b) Fuse.east=a++headToken b::z := by
  let d := Fuse.due m
  let h := Quay.extent Fuse.east
  let k := (d+1+h).log2+1
  let y b := line (track m b) 0 (fun _ => false) 0 Fuse.east
  let f b (i : Nat) := Token.dc (Quay.phase 0) (y b i) (y b i)
  let a := cells (Scan.period k) (fun i => Token.kc (Scan.stage 0 i))++[Token.sc]
  let z := cells (d+h) (fun i => f false (1+i))++[Token.ec (Quay.phase 0)]
  refine ⟨a,z,?_⟩
  intro b
  have q : y b 0=binary b true := by
    have r := flags m b 0 0 (fun _ => false) Fuse.east 0 (by unfold Fuse.due;omega)
    simpa [y] using r
  have v : f b 0=headToken b := by rw [show f b 0=Token.dc _ _ _ by rfl,q];rfl
  have o (i : Nat) : f b (1+i)=f false (1+i) := by
    unfold f y
    rw [initialTail m b (by omega)]
  unfold Quay.launch Well.board Well.first
  simp only [track,Nat.zero_add]
  change (a++cells (d+1+h) (f b))++[Token.ec (Quay.phase 0)]=_
  rw [show d+1+h=1+(d+h) by omega,Well.splitCells]
  have e : cells 1 (f b)=[headToken b] := by rw [Well.longer,v];rfl
  rw [e]
  simp only [z,o,List.append_assoc,List.cons_append,List.nil_append]

theorem oneHot (m : Nat) (σ : Device) :
    let t := scanner σ
    ∃ a z : List Bool,∃ i : Bool → Nat, i false≠i true ∧
      ∀ b, i b<t.size ∧ Quay.tape σ (track m b) Fuse.east=
        a++List.replicate (i b) false++true::(List.replicate (t.size-i b-1) false++z) := by
  obtain ⟨a,z,h⟩ := sourceSplit m
  let t := scanner σ
  refine ⟨t.encode a,t.encode z,fun b => t.addr (headToken b),?_,?_⟩
  · intro u
    change t.addr (headToken false)=t.addr (headToken true) at u
    have e := (t.decode 0 (headToken false)).2
    rw [Tag.Table.position,u,←Tag.Table.position,(t.decode 0 _).2] at e
    exact (show headToken true≠headToken false by decide) e
  intro b
  have v : t.width (headToken b)=t.size := by
    rw [Tag.Table.width,show t.delta _=0 from (rfl : t.delta (headToken b)=0)]
    rfl
  refine ⟨by rw [←show t.width (headToken b)=(scanner σ).size from v];exact t.spacing _,?_⟩
  rw [Quay.tape,h]
  change t.encode _=_
  simp only [Tag.Table.encode,List.flatMap_append,List.flatMap_cons,Tag.Table.token,
    v,List.append_assoc,List.cons_append]
  rfl

end Rule30.Watched.Control.Seven.Edge.Flare
