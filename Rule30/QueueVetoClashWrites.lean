import Rule30.QueueVetoClashDates

/-! Every X/Y record causes an actual earlier append on the
same moving path. The two cases write different words. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open ForwardLoom.Bobbin.Logic (bit)
open HiddenTile.Ivy.Fifo (line table cursor tick)

def writes (n : Nat) := 15480*n+544

theorem slot {u : Word} {j : Nat} (l : j<u.length) :
    ∃ z b v, u=z++b::v ∧ z.length=j := by
  induction u generalizing j with
  | nil => simp at l
  | cons a u ih =>
    cases j with
    | zero => exact ⟨[],a,u,rfl,rfl⟩
    | succ j =>
      obtain ⟨z,b,v,g,h⟩ := ih (Nat.lt_of_succ_lt_succ l)
      exact ⟨a::z,b,v,by rw [g];rfl,by rw [List.length_cons,h]⟩

def stretch (b : Bool) : Word := if b then [false,false] else [false]
def residue (b : Bool) : Word := if b then [false,false] else [false,false,false]

theorem productive (ps : Pairs) (j : Nat) (h : j<writes ps.length) :
    ∃ i, (i=5*j+1 ∨ i=5*j+2) ∧ i<index ps.length ∧
      ∃ u, (current ps i).tape=true::u ∧
      ((current ps (i+1)).tape=u++X ∨ (current ps (i+1)).tape=u++Y) := by
  obtain ⟨z,b,v,g,r⟩ := slot (u:=records ps) (j:=j) (by rw [recordsLength];exact h)
  let a := z.flatMap bit++stretch b
  let c := true::(residue b++load v)
  let i := a.length
  have e : input ps=a++c := by
    rw [input,g,load,List.flatMap_append,List.append_assoc]
    unfold a c
    rw [List.flatMap_cons,List.append_assoc,List.append_assoc]
    cases b <;> rfl
  have l : i=5*j+1 ∨ i=5*j+2 := by
    have p := ForwardLoom.Bobbin.Fifo.load.length z
    rw [load,List.length_append,r,List.length_cons,List.length_nil] at p
    unfold i a
    rw [List.length_append]
    have m : (stretch b).length=1 ∨ (stretch b).length=2 := by cases b <;> decide
    omega
  have f := sweep (t:=0) (w:=input ps) (x:=a) (y:=c) e
  rw [Nat.zero_add] at f
  let u := residue b++load v++children (scan 0 a).ones
  have p : (current ps i).tape=true::u := f
  refine ⟨i,l,by unfold writes at h;rw [growth];omega,u,p,?_⟩
  change line program (input ps) (i+1)=_ ∨ line program (input ps) (i+1)=_
  rw [tick,show line program (input ps) i=true::u from p]
  rcases l with a|a
  · have q : cursor program i=⟨1,by decide⟩ := by apply Fin.ext;change i%5=1;omega
    rw [table,q];exact Or.inr rfl
  have q : cursor program i=⟨2,by decide⟩ := by apply Fin.ext;change i%5=2;omega
  rw [table,q];exact Or.inl rfl

theorem earlier (ps : Pairs) (k j : Nat) (l : j<writes ps.length) :
    ∃ i, (i=5*j+1 ∨ i=5*j+2) ∧
      Board.commandAt (input ps) i<Board.commandAt (input ps) (i+1) ∧
      Board.commandAt (input ps) (i+1)<(board ps k).opening ∧
      ∃ u, (current ps i).tape=true::u ∧
      ((current ps (i+1)).tape=u++X ∨ (current ps (i+1)).tape=u++Y) := by
  have q := matchesAt ps k
  obtain ⟨i,a,c,z⟩ := productive ps j l
  have d : i+1<(board ps k).index := by
    change i+1<index ps.length
    rw [growth];unfold writes at l;omega
  have r := q.follow
  rw [←q.launch] at r
  exact ⟨i,a,q.ordered _ _ (by omega) (by omega),Nat.lt_trans (q.ordered _ _ d (by omega)) r,z⟩

end Rule30.QueueVeto.Clash
