import Rule30.TransitPostPacket

/-!
A transferred bit toggles a chosen raw memory location. Before the
transfer every lower logical digit must be zero. All higher digits
and the target are free. The command itself remains visible beside
the target, and the choice of command has no effect anywhere farther
left through completion of the transfer.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open Arithmetic (Tape Agree)
open West.Wait (Message)

def send (n i k : Nat) (b : Bool) (x : Row) := load (packet n (side i) b x) k

def Clear (i n k : Nat) := Agree i (idle n k) (fun _ => false)

variable {x : Row} {i k n t : Nat} {b : Bool} {j : Int}

theorem gap (l : Clear i n k) (le : 2≤n) (even : n%2=0) (x : Row) (b : Bool)
    (j : Int) (lo : ray i<j) (hi : j<slot (side i)) : frame (send n i k b x) n j=false := by
  by_cases low : j<14
  · have m := packet.ok n le (side i) b x
    rw [send,waiting m k n (by omega) j low,cleared l j lo low]
  exact (packet.contact le even k (side i) b x).2.1 j (by omega) hi

theorem written (l : Clear i n k) (le : 2≤n) (even : n%2=0) (x : Row) (b : Bool) :
    frame (send n i k b x) (n+travel i) (ray i)=(idle n k i ^^ b) := by
  obtain ⟨pos,eq⟩ := travel.exact i
  have m := packet.ok n le (side i) b x
  rw [Ruler.add,connect pos (fun j lo hi => gap l le even x b j lo (by omega)),eq,send,
    (packet.contact le even k (side i) b x).2.2]
  rw [waiting m k n (by omega) _ (below i)]
  rfl

/-- All farther cells have the same histories through the write,
even under arbitrary changes to the remaining incoming suffix. -/
theorem unaffected (n i k : Nat) (b c : Bool) (x y : Row) (le : 2≤n) (even : n%2=0)
    (t : Nat) (early : t≤n+travel i) (j : Int) (lo : j<ray i) :
    frame (send n i k b x) t j=frame (send n i k c y) t j := by
  have low (u : Nat) (e : u≤n) (a : Int) (lt : a<14) :
      frame (send n i k b x) u a=frame (send n i k c y) u a := by
    rw [send,send,waiting (packet.ok _ le _ _ _) k u e _ lt,
      waiting (packet.ok _ le _ _ _) k u e _ lt]
  by_cases finish : t≤n
  · exact low _ finish _ (Int.lt_trans lo (below _))
  rw [show t=n+(t-n) by omega,Ruler.add,Ruler.add]
  apply light_cone
  intro a _ hi
  by_cases left : a<14
  · exact low _ (by omega) _ left
  have := (travel.exact i).2
  rw [send,send,(packet.contact le even k (side i) b x).2.1 a (by omega) (by omega),
    (packet.contact le even k (side i) c y).2.1 a (by omega) (by omega)]

theorem passing (l : Clear i n k) (le : 2≤n) (even : n%2=0) (x : Row) (b : Bool)
    (t : Nat) (early : t<travel i) :
    frame (send n i k b x) (n+t) (slot (side i)-2*t)=b := by
  have eq := (travel.exact i).2
  cases t with
  | zero =>
    simp only [Nat.add_zero,Int.ofNat_zero,Int.mul_zero,Int.sub_zero]
    exact (packet.contact le even k (side i) b x).2.2
  | succ t =>
    rw [Ruler.add,connect (by omega) (fun j lo hi => gap l le even x b j (by omega) (by omega)),
      gap l le even _ _ _ (by omega) (by omega),Int.sub_add_cancel,Bool.false_xor]
    exact (packet.contact le even k (side i) b x).2.2

private theorem neighbor (le : 4≤n) (even : n%2=0) (i k : Nat) (x : Row) (b : Bool) :
    frame (send n i k b x) n (slot (side i)+1)=side i := by
  have low : 2≤n := by omega
  rw [send]
  cases e : side i with
  | true => exact extra (loaded (packet.ok n low true b x) k) le
  | false =>
    let z := load (packet n false b x) k
    change frame z n 16=false
    cases b with
    | false =>
      have h : Message z n false := loaded (packet.ok n low false false x) k
      have v : z (14+2*n)=false := by
        unfold z
        rw [load,if_neg (by omega),packet,if_neg (by omega),if_neg (by omega),if_pos rfl]
        rfl
      rw [alternative h even,v,Bool.false_and]
    | true =>
      have m : Message z n true := loaded (packet.ok n low false true x) k
      exact low_neighbor m

private theorem empty_slot (l : Clear i n k) (le : 2≤n) (even : n%2=0) (x : Row) (b : Bool) :
    Stream.Empty (frame (send n i k b x) n) (slot (side i)+1) (travel i-1) := by
  have eq := (travel.exact i).2
  have ht := (travel.exact i).1
  intro j lo hi
  exact gap l le even x b j (by omega) (by omega)

theorem beside (l : Clear i n k) (le : 4≤n) (even : n%2=0) (x : Row) (b : Bool) :
    frame (send n i k b x) (n+travel i) (ray i+1)=(b || side i) := by
  have ⟨ht,eq⟩ := travel.exact i
  have h : 2≤n := by omega
  have q := (empty_slot l h even x b).read
  rw [Nat.sub_add_cancel ht,Int.add_sub_cancel,neighbor le even i k x b,
    Carrier.ray,show slot (side i)+1-↑(travel i)=ray i+1+↑(travel i) by omega] at q
  rw [Ruler.add,frame,q]
  have p := (packet.contact h even k (side i) b x).2.2
  rw [send,p]

theorem copy (l : Clear i n k) (le : 4≤n) (even : n%2=0) (x : Row) (b : Bool)
    (dist : 2≤travel i) :
    frame (send n i k b x) (n+travel i) (ray i+2)= !b := by
  have h : 2≤n := by omega
  have u := empty_slot l h even x b
  have e := u.wait.1
  rw [Int.add_sub_cancel] at e
  have z : frame (send n i k b x) n (slot (side i))=b :=
    (packet.contact h even k (side i) b x).2.2
  rw [z] at e
  have g := (u.short (show travel i-2≤travel i-1 by omega)).read
  rw [show travel i-2+1=travel i-1 by omega,Int.add_sub_cancel,z,neighbor le even i k x b] at g
  have eq := (travel.exact i).2
  rw [Ruler.add,frame,show ray i+2+↑(travel i)=slot (side i)+2-↑(travel i) by omega]
  change Carrier.ray _ (travel i) _=_
  rw [show travel i=travel i-1+1 by omega,Carrier.advance,Int.add_sub_cancel,
    show slot (side i)+2-1=slot (side i)+1 by omega,e,g]
  cases sideEq : side i
  · cases b with
    | true => simp [localRule]
    | false =>
      have p : frame (send n i k false x) n (slot (side i)+2)=true := by
        rw [send,sideEq]
        exact extra (loaded (packet.ok n h false false x) k) le
      have q : Stream.Empty (frame (send n i k false x) n) (slot (side i)+2) (travel i-2) := by
        intro j lo hi
        by_cases is : j=slot (side i)
        · rwa [is]
        exact gap l h even x false _ (by omega) (by omega)
      have r := q.read
      rw [show travel i-2+1=travel i-1 by omega,p,Bool.or_true,sideEq] at r
      rw [r]
      rfl
  simp [localRule]

end Rule30.Transit.Post
