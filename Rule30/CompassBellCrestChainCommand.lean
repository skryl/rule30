import Rule30.CompassBellCrestChainBefore

/-!
The first report in generation d is on its last actual symbol.
For d positive this is a generated one. The complete command
count to that visit grows exponentially in d.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
open Pulse (Word)
open Aligned (colours)
open CTS (next)

theorem coloursBlocks (d n : Nat) :
    colours (table d) (zero d) (blocks d n)=List.replicate n (zero d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks,Aligned.split,basic,
      Aligned.still (table d) _ (d+2) (Nat.mod_self _),ih,List.replicate_succ]
    have q : colours (table d) (zero d) (base d)=[zero d] :=
      atUnit (table d) (d+2) 0 (by change 0<d+2;omega)
    rw [q];rfl

def front (d : Nat) := blocks d (2^d)++List.replicate (d+1) false

theorem weight (d : Nat) : (front d).length=2^d*(d+2)+(d+1) := by
  rw [front,List.length_append,count,List.length_replicate]

theorem reaches (d : Nat) :
    Aligned.shift (table d) (zero d) (front d).length=(table d).mark := by
  apply Fin.ext
  rw [weight]
  change (0+(2^d*(d+2)+(d+1)))%(d+2)=d+1
  rw [Nat.zero_add,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem waits (d : Nat) : (table d).mark∉colours (table d) (zero d) (front d) := by
  rw [front,Aligned.split,coloursBlocks,zeros,List.append_nil,List.mem_replicate]
  rintro ⟨_,h⟩
  have e : d+1=0 := congrArg Fin.val h
  omega

theorem queueEnd (d : Nat) (h : 0<d) :
    queue d true d=⟨zero d,front d++[true]⟩ := by
  obtain ⟨k,rfl⟩ : ∃ k,d=k+1 := ⟨d-1,by omega⟩
  have a : (queue (k+1) true (k+1)).phase=zero (k+1) := by
    conv => lhs;rw [queue,stage,Aligned.more]
    exact (orbit _ true k (.inl (by omega))).2
  have b : (queue (k+1) true (k+1)).tape=front (k+1)++[true] := by
    rw [nextTape _ _ _ (.inl (by omega)),if_pos rfl,front,List.append_assoc,unit,
      show k+1+2-(k+2)-1=0 by omega,List.replicate_zero]
  cases e : queue (k+1) true (k+1) with
  | mk q w =>
    rw [e] at a b
    change q=zero (k+1) at a
    change w=front (k+1)++[true] at b
    rw [a,b]

theorem transition (d : Nat) (h : 0<d) :
    First (table d) (CTS.initial (table d).prog (seed d true))
      (startAt d true d+(front d).length) := by
  have q : First (table d) (queue d true d) (front d).length := by
    rw [queueEnd d h]
    exact last _ _ _ [] (waits d) (reaches d)
  constructor
  · intro j l
    by_cases e : j<startAt d true d
    · exact past d d (Nat.le_refl _) _ e
    rw [show j=startAt d true d+(j-startAt d true d) by omega,plus (p:=table d),
      show iterateSource next _ (startAt d true d)=_ from arrival d true d]
    exact q.1 _ (by omega)
  rw [plus (p:=table d),show iterateSource next _ (startAt d true d)=_ from arrival d true d]
  exact q.2

def command (d : Nat) := (2^(d+1)+d-2)*(d+2)+(d+1)

theorem actual (d : Nat) :
    First (table d) (CTS.initial (table d).prog (seed d true)) (command d) := by
  cases d with
  | zero =>
    refine ⟨?_,⟨rfl,rfl⟩⟩
    intro j l
    change j<1 at l
    rw [show j=0 by omega]
    intro g
    have : (0:Nat)=1 := congrArg Fin.val g.1
    omega
  | succ k =>
    have e := transition (k+1) (by omega)
    rw [length _ k (by omega),weight,←Nat.add_assoc,←Nat.add_mul] at e
    have a : 0<2^(k+1) := Nat.pow_pos (by decide)
    rw [command,Nat.pow_succ 2 (k+1),show 2^(k+1)*2+(k+1)-2=
      (2^(k+1)+k-1)+2^(k+1) by omega]
    exact e

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
