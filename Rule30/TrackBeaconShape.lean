import Rule30.TrackBeaconWhole
import Rule30.TrackBeaconRadix

/-! The unbounded bank on the actual universal Twin compiler input
consists of two repeated copies of one fixed bit block. All other
blocks are independent of the interpreted program and both counters. -/
namespace Rule30.TrackBeacon.Residue
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def layout (u v w z : Word) (j : Nat) :=
  u++copies v (2^j-1)++w++copies v (2^j-1)++z

def rowWord (j : Nat) :=
  Twin.input Universal.program (⟨Universal.entry,j,0⟩ : Two.Config (Fin Universal.size))

private theorem repeated {α : Type} (f : Sym α → Word) (x y z : α) (n : Nat) :
    ((Track.mark true ((List.replicate (n+1) x ++ [y]) ++ z ::
      (List.replicate (n+1) x ++ [y]))) ++ [Sym.last]).flatMap f=
      f (.cell true x)++copies (f (.cell false x)) n++
      (f (.cell false y)++f (.cell false z)++f (.cell false x))++
      copies (f (.cell false x)) n++(f (.cell false y)++f .last) := by
  simp only [List.replicate_succ, List.cons_append,Track.mark,List.map_append,List.map_cons,List.map_nil,
    List.map_replicate,List.flatMap_append,List.flatMap_cons,List.flatMap_replicate,
    List.flatMap_nil,List.append_nil,List.nil_append,List.append_assoc,copies]

private theorem form {m : Nat} (p : Fin m → Two.Instr (Fin m)) (q : Fin m) :
    ∃u v w z,∀j,Twin.input p ⟨q,j,0⟩=layout u v w z j := by
  let a := Twin.symbols m
  let c := Twin.controller p
  let f := fun t => Weave.input (a.block c (a.program c) t)
  let x := Twin.Cell.token q (some true)
  let y := Twin.Cell.token q (some false)
  let z := Twin.Cell.seam q
  refine ⟨f (.cell true x),f (.cell false x),
    f (.cell false y)++f (.cell false z)++f (.cell false x),
    f (.cell false y)++f .last,?_⟩
  intro j
  have b : Twin.compact (⟨q,j,0⟩ : Two.Config (Fin m))=
      (List.replicate (2^j) x ++ [y]) ++ z :: (List.replicate (2^j) x ++ [y]) := by
    simp [Twin.compact,Twin.load,Twin.initial,x,y,z]
  rw [Twin.input,Twin.word,b,Alphabet.input,Alphabet.raw,Alphabet.tape,
    Weave.input,List.flatMap_assoc]
  rw [show 2^j=2^j-1+1 from (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm]
  exact repeated f x y z _

theorem shape : ∃u v w z,∀j,rowWord j=layout u v w z j :=
  form Universal.program Universal.entry

theorem encoded (r : Radix) (start : Nat) {m : Nat} (h : 0<m) :
    Repeats (fun j => r.apply (rowWord j) start%m) := by
  obtain ⟨u,v,w,z,g⟩ := shape
  obtain ⟨a,p,hp,l⟩ := r.cycle v h
  refine ⟨a,p,hp,?_⟩
  intro x y b d e
  dsimp only
  rw [g,g,layout,layout]
  exact Radix.sandwich _ _ _ _ h (l _ _ b d e)

end Rule30.TrackBeacon.Residue
