import Rule30.GridDelayCounter

/-!
The measured bit is a physical input to the next packet. At the
reference tick both lower neighbors are zero. Rule 30 copies the
measured bit into the next packet one tick later.
-/
namespace Rule30.Grid.DelayWord
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

theorem pending (x : Word) (g : Nat) (es fs : List Edit) (u : Word)
    (h : 0≤total x es) :
    Cold (frame (install x g (es++fs) u) (reference x.length g es))
      (probe x g es fs u) 2 (Scale.wire (modify fs++ask 1 u) (bound (es++fs) u)) := by
  let w := script x g (es++fs) u
  let k := bound (es++fs) u
  let y := install x g (es++fs) u
  let z := part x g es
  have a : Loaded y (Scale.start w) (Scale.wire w k) := (Balance.ready ..).1
  have b : y (Scale.start w+957)=false := Balance.above _ _ _ (Int.le_refl _)
  rw [show Scale.wire w k=blocks z++Scale.wire (modify fs++ask 1 u) k by
    unfold w z; rw [split_part x g es fs u,split]] at a
  have f : Loaded y (Scale.start w) (blocks z) := ⟨prefix_cold a.1,a.2⟩
  have d := (distance x g es).2.2
  have p := suffix a.1
  have l : reference x.length g es≤duration (blocks z) false := by
    rw [time_expanded]; unfold z; omega
  have c := p.wait (t:=reference x.length g es) fun r hr =>
    f.idle b (Nat.lt_of_lt_of_le hr l)
  have e := alignment (blocks z) false
  have v : state (blocks z) false=false := by
    rw [blocks,(Weave.read ..).1,value_expanded]
    exact (subtotal ..).1
  rw [v,show phase false=2 from rfl,time_expanded] at e
  have m : (17+offset (blocks z)+reference x.length g es)%34=2%34 := by
    unfold z at *
    omega
  have r := c.adjust m
  rw [(block_lengths ..).1,(distance x g es).1] at r
  exact r

set_option exponentiation.threshold 2048 in
private theorem ends (b : Block) :
    2≤span b ∧ (field b 2).testBit (span b-2)=false ∧
      (field b 2).testBit (span b-1)=false := by
  cases b <;> decide +kernel

theorem neighbors {y : Row} {r : Int} {w : Script} {k : Nat}
    (h : Cold y r 2 (Scale.wire w k)) : y (r-2)=false ∧ y (r-1)=false := by
  have e : ∃ b bs, Scale.wire w k=b::bs := by
    rw [Scale.wire,Scale.line,closed]
    cases program (Scale.expand w) with
    | nil => exact ⟨_,_,rfl⟩
    | cons b bs => exact ⟨_,_,rfl⟩
  obtain ⟨b,bs,q⟩ := e
  rw [q,Cold] at h
  obtain ⟨l,u,v⟩ := ends b
  rw [show r-2=r-↑(span b)+↑(span b-2:Nat) by omega,
    show r-1=r-↑(span b)+↑(span b-1:Nat) by omega,
    h.1 _ (by omega),h.1 _ (by omega),u,v]
  exact ⟨rfl,rfl⟩

def replace (y : Row) (r : Int) (b : Bool) : Row := fun i => if i=r then b else y i

theorem gate (x : Word) (g : Nat) (es fs : List Edit) (u : Word)
    (h : 0≤total x es) :
    let t := reference x.length g es
    let r := probe x g es fs u+↑t
    let y := run (install x g (es++fs) u) t
    (step y (r-1)=true ↔ 0<total x es) ∧
    ∀ b, step (replace y r b) (r-1)=b := by
  dsimp only
  let r := probe x g es fs u+↑(reference x.length g es)
  let y := run (install x g (es++fs) u) (reference x.length g es)
  have n := neighbors (pending x g es fs u h)
  have a : y (r-1-1)=false := by
    unfold r y; unfold frame at n
    rw [show probe x g es fs u+↑(reference x.length g es)-1-1=
      probe x g es fs u-2+↑(reference x.length g es) by omega,n.1]
  have b : y (r-1)=false := by
    unfold r y; unfold frame at n
    rw [show probe x g es fs u+↑(reference x.length g es)-1=
      probe x g es fs u-1+↑(reference x.length g es) by omega,n.2]
  change (step y (r-1)=true ↔ _) ∧ ∀ c, step (replace y r c) (r-1)=c
  constructor
  · rw [step,a,b,show r-1+1=r by omega,show localRule false false (y r)=y r by
      cases y r <;> rfl]
    exact nonzero x g es fs u h
  intro c
  rw [step,replace,if_neg (by omega),replace,if_neg (by omega),replace,if_pos (by omega),a,b]
  cases c <;> rfl

end Rule30.Grid.DelayWord
