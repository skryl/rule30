import Rule30.BobbinLogicReturnNormalCheck

/-! Short normalized words admit distinguishing tests uniformly.
The alternative digit is shifted to zero. The 22 paths below
cover all 500 padded words whose leading digit is nonzero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
open Branch (sec)
open Stack (Same)
open Stack.Countdown (Counts)
open Energy (mass)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def probes : List Tape := [
  [0,0,0,1,2], [1,0,1,1], [4,0,1,1], [2,0,0,0,2], [2,1,0,2],
  [0,1,0,1,1], [0,0,1,2], [1,4,2,2], [0,4,2,2], [2,3,2,2],
  [1,3,0,1], [2,3,0,1], [1,4,3,1], [1,0,0,2], [0,0,0,1,0],
  [0,4,0,1], [0,0,4,2], [0,0,1,0], [0,1,4,0,1], [0,1,2,0,1],
  [1,3,1], [4,3,4,2]]

/-- One probe index per triple in lexicographic order, first index
in the low byte. These bytes only speed up certificate checking. -/
def indices : Nat → Nat
  | 1 => 0x2020603030300060000000000000302020202030600000400010101020101000001000200000001150006000002010102010107010c010706070606010601010701040101010d07010101020000020002000000020105010501000001000504040c0303030303030e0101010401010501010109030101030301010101
  | 2 => 0x107010c010700070000000000000701130101010d000001000505050508000000000007000000050300000000030000000011000011000800000000000000000100000100050c0a070d070300000300030000000303050503030000050003130505050503030303030503050303010301010703030101010305010301
  | 3 => 0x2020b020402020202080202020b08020402020404040f040400000000040200000400100000080000000000040500000500020202021202000005000200000002090006000002060202020b080f040410000008000b000000000800000004090000000002020205080000000000020000000202000000000200000000
  | 4 => 0x109010102020209020601030103010301010101040614040404090a04040400000406090606060a0e000000041200000000000001000002000000000200000100000000000a03030101010202030206010101020101020101010203010103030101010104060604040400060000000000000a06040e04040400000400
  | _ => 0

def pick (i j k l : Digit) :=
  let off := 8*(25*j.val+5*k.val+l.val)
  probes[((indices i.val >>> off) % 256)]?.getD []

theorem table : ∀i j k l : Digit,i≠0 → test [i,j,k,l] 0 (pick i j k l)=true := by
  decide +kernel

theorem four {i : Digit} (j k l : Digit) (d : i≠0) : Excludes [i,j,k,l] 0 := by
  exact tested (table i j k l d)

theorem short {i : Digit} {u : Tape} (d : i≠0) (l : u.length≤3) : Excludes (i::u) 0 := by
  rcases u with _|⟨j,_|⟨k,_|⟨m,w⟩⟩⟩
  · exact fromPrefix (v:=[0,0,0]) (four 0 0 0 d)
  · exact fromPrefix (v:=[0,0]) (four j 0 0 d)
  · exact fromPrefix (v:=[0]) (four j k 0 d)
  have h : w=[] := by simpa using l
  rw [h]
  exact four j k m d

theorem small {u : Tape} (l : u.length≤4) : Clear u := by
  induction u with
  | nil => trivial
  | cons i u ih =>
    rw [List.length_cons] at l
    refine ⟨fun d h => relative _ d ?_,ih (by omega)⟩
    rw [move,List.map_cons]
    apply short ((show ∀d i : Digit,d≠i → 0-d+i≠0 by decide) d i h)
    rw [List.length_map]
    omega

theorem smallAction {a b : Tape} (l : mass a≤4) : Same a b ↔ send 0 a=send 0 b :=
  determines (small (by rw [Energy.mass.length];exact l))

theorem smallCuts {l r : Tape} (e : mass (l++r)≤4)
    (q : Digit) (u : Tape) (p : 0<mass u) (h : Nat) :
    ¬Counts ⟨q,l,u,r⟩ h :=
  allUnits (small (by rw [Energy.mass.length];exact e)) q u p h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
