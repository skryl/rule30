import Rule30.HiddenTileRelayPulse
import Rule30.Simulation

/-!
The same single launch cell serves a sequence of independently set
hidden symbols. Two samples per contact are physical cells. A finite
word is followed by an infinite sequence of zero symbols.
-/
namespace Rule30.HiddenTile.Relay
open Ruler (frame)

theorem seedBits : ∀ i : Fin 234, (initial false).testBit i.val =
    if i.val=89 then true else (tile false).testBit (i.val%26) := by
  decide +kernel

/-- Positive rays of the carrier are all ordinary zero tiles. -/
def labels (a : Data) (i : Int) := if i<0 then tags a i else false

theorem labels_eq (a : Data) (i : Int) :
    labels a (i/26)=if i<0 then tags a (i/26) else false := by
  unfold labels
  split <;> split <;> first | rfl | omega

def row (a : Data) (launch : Bool) : Row := fun i =>
  if i=89 then launch else braid (labels a) 0 i

theorem armed (a : Data) : Installed (row a true) 0 a := by
  constructor
  · intro i hi
    rw [row,if_neg (by omega),Int.sub_zero,braid,braid,labels,if_pos (by omega)]
  intro i hi
  have z : (initial false).testBit i =
      if i=89 then true else (tile false).testBit (i%26) := seedBits ⟨i,hi⟩
  rw [z,row,Int.zero_add]
  by_cases e : i=89
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (by omega),braid,labels,if_neg (by omega),lane,
    show ((↑i:Int)%26).toNat=i%26 by omega]
  rfl

theorem sleeping (a : Data) : row a false=braid (labels a) 0 := by
  funext i
  rw [row]
  split
  · subst i
    rw [braid,labels,if_neg (by decide)]
    rfl
  rfl

theorem single (a : Data) (i : Int) : row a false i≠row a true i ↔ i=89 := by
  by_cases h : i=89 <;> simp [row,h]

def time (n : Nat) := 68*(n+1)
def site (n : Nat) : Int := 68-10*↑n

theorem awake (a : Data) (n : Nat) :
    Transfer (row a true) (time n) (site n) (a n) := by
  have z := (armed a).pulse n
  rw [Int.zero_add] at z
  exact z

theorem asleep (a : Data) (n : Nat) :
    run (row a false) (time n+24) (site n+6)=false ∧
      run (row a false) (time n+34) (site n+3)=false := by
  have u := congrFun (idle (labels a) (time n+24)) (site n+6-↑(time n+24))
  have v := congrFun (idle (labels a) (time n+34)) (site n+3-↑(time n+34))
  rw [frame,Int.sub_add_cancel,braid,lane,clock,
    show (time n+24)%17=7 by unfold time;omega,
    show ((site n+6-↑(time n+24))%26).toNat=8 by unfold time site;omega] at u
  rw [frame,Int.sub_add_cancel,braid,lane,clock,
    show (time n+34)%17=0 by unfold time;omega,
    show ((site n+3-↑(time n+34))%26).toNat=21 by unfold time site;omega] at v
  rw [sleeping,u,v]
  have p : ∀ b, (orbit b 7).testBit 8=false := by decide +kernel
  have q : ∀ b, (orbit b 0).testBit 21=false := by decide +kernel
  exact ⟨p _,q _⟩

def stream (w : List Bool) : Data := fun i => w[i]?.getD false
def edge (w : List Bool) : Int := -78*↑w.length

def patch (a : Bool) (w : List Bool) :=
  List.ofFn fun i : Fin (104-edge w).toNat => row (stream w) a (edge w+↑i.val)

def code (a : Bool) : Encoding where
  left := ⟨List.ofFn fun i : Fin 26 => (tile false).testBit (25-i.val),by simp⟩
  right := ⟨List.ofFn fun i : Fin 26 => (tile false).testBit i.val,by simp⟩
  start := edge
  data := patch a

theorem encoded (a : Bool) (w : List Bool) : (code a).row w=row (stream w) a := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i hi
    have l : w.length≤(-1-i/26).toNat/3 := by unfold edge at hi;omega
    have z : stream w ((-1-i/26).toNat/3)=false := by
      rw [stream,List.getElem?_eq_none l];rfl
    have low : labels (stream w) (i/26)=false := by simp [labels,tags,z]
    rw [row,if_neg (by unfold edge at hi;omega),braid,low,lane]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    change (tile false).testBit _=(tile false).testBit _
    congr 1;unfold edge at *;omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show edge w+↑(i-edge w).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have l : 104≤i := by unfold edge at *;omega
  rw [row,if_neg (by omega),braid,labels,if_neg (by omega),lane]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  change (tile false).testBit _=(tile false).testBit _
  congr 1;unfold edge at *;omega

theorem read (a : Bool) (w : List Bool) (n : Nat) :
    run ((code a).row w) (time n+24) (site n+6)=(a && stream w n) ∧
      run ((code a).row w) (time n+34) (site n+3)=(a && stream w n) := by
  rw [encoded]
  cases a
  · exact asleep _ _
  simp only [Bool.true_and]
  exact ⟨(awake _ _).1,(awake _ _).2.1⟩

theorem transfer (w : List Bool) (n : Nat) :
    Transfer ((code true).row w) (time n) (site n) (stream w n) := by
  rw [encoded]
  exact awake _ _

end Rule30.HiddenTile.Relay
