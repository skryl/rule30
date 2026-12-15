import Rule30.ForwardLoomSwitchMask

/-! Three physical operations have identical travel times and
displacements. Each input pattern occupies at most seven sites
immediately below the ten-cell packet. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Center (word_bit words_equal)
open Center.Reverse (word short)

inductive Op where
  | swap | cycle | merge
  deriving DecidableEq, Repr

def Op.act : Op → State → State
  | swap, .first => .second
  | swap, .second => .first
  | swap, .third => .third
  | cycle, .first => .second
  | cycle, .second => .third
  | cycle, .third => .first
  | merge, .first => .second
  | merge, _ => .third

def Op.size : Op → Nat
  | swap => 0
  | cycle => 7
  | merge => 2

def Op.letter : Op → Nat
  | cycle => 117
  | _ => 0

def Op.width : Op → Nat
  | cycle => 15
  | _ => 10

def Op.moves : Op → State → Nat
  | swap, .third => 0x23c33279ffffff
  | swap, _ => 0x8f0cc9e3c33278f0ccf
  | cycle, .second => 0xffffffff
  | cycle, _ => 0xc9e3c33278f0ccf
  | merge, .first => 0xc01cc9e3c33278f0ccf
  | merge, _ => 0xc0000010003ffffffff

def plate (a : Int) (u : Nat) : Row := fun i => bit (124-39*↑u+(i-a))

def key (o : Op) (a : Int) (x : Row) : Row := fun i =>
  if i<a-↑o.size then plate a 0 i
  else if i<a then o.letter.testBit (i-(a-↑o.size)).toNat
  else x i

private theorem limits (o : Op) (b : State) :
    o.letter<2^o.size ∧ 10≤o.width ∧ o.size≤o.width ∧ o.width-o.size≤10 ∧
    (o.moves b).testBit 0=true ∧ drift (o.moves b) 78=39-↑o.size := by
  cases b <;> cases o <;> decide +kernel

theorem splitWord (x : Row) (a : Int) (k v : Nat) :
    word x a (k+v)=word x a k+2^k*word x (a+↑k) v := by
  induction k generalizing a with
  | zero => simp [word]
  | succ k ih =>
    rw [Nat.succ_add,word,ih,word,Nat.pow_succ,show a+↑(k+1:Nat)=a+1+↑k by omega,
      Nat.mul_comm (2^k) 2,Nat.mul_assoc] <;> omega

theorem keyWord (o : Op) (a : Int) (x : Row) :
    word (key o a x) (a-↑o.size) o.width=
      o.letter+2^o.size*(word x a 10%2^(o.width-o.size)) := by
  obtain ⟨ht,_,e,g,_⟩ := limits o .first
  let k := o.width-o.size
  have f : word (key o a x) (a-↑o.size) o.size=o.letter := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases z : i<o.size
    · rw [word_bit _ _ z,key,if_neg (by omega),if_pos (by omega),
        show (a-↑o.size+↑i-(a-↑o.size)).toNat=i by omega]
    have b := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show o.size≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht b),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) b)]
  have q : word (key o a x) a k=word x a k := by
    apply words_equal
    intro i hi
    rw [key,if_neg (by omega),if_neg (by omega)]
  rw [Register.clip _ _ g]
  conv => lhs;arg 3;rw [show o.width=o.size+k by dsimp [k];omega]
  rw [splitWord,Int.sub_add_cancel,f,q]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem accepts (o : Op) (b : State) (z : Nat)
    (h : Holds b z) :
    (preimage o.width (o.moves b) (o.act b) 78).testBit
      (o.letter+2^o.size*(z%2^(o.width-o.size)))=true := by
  cases b <;> rw [Holds] at h
  · rcases h with rfl|rfl <;> cases o <;> decide +kernel
  · rw [h];cases o <;> decide +kernel
  rw [h];cases o <;> decide +kernel

theorem transit {n : Nat} {x : Row} {b : State} (h : Packet x (n+3) b) (o : Op) :
    let y := key o (atSite (n+3)) x
    Packet (run y 78) n (o.act b) ∧ Clear y (atSite n) 78 := by
  obtain ⟨_,hw,_,_,q,f⟩ := limits o b
  dsimp only
  apply execute hw q
  have z : atSite n+drift (o.moves b) 78=atSite (n+3)-↑o.size := by
    dsimp [atSite,site];omega
  rw [z]
  constructor
  · intro i hi
    rw [key,if_pos hi,plate]
    apply same
    dsimp [phaseAt]
    omega
  rw [keyWord]
  exact accepts o b _ h.read

end Rule30.ForwardLoom.Switch
